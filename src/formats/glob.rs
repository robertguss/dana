//! Zero-crate glob expansion, Hive partition extraction, and unified instant-mode source loading.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{self, Cursor, Read};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use crate::core::bigint::BigInt;
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TableTy, TagSet};
use crate::db::schema_lock::{SchemaLockFile, discover_schema_lock, load_schema_lock};
use crate::db::{SqlDialect, SqlParam, open_connection, percent_encode, quote_sql_ident};
use crate::formats::compress::{open_auto_decoded_file, strip_compression_ext};
use crate::formats::infer::{
    InferFormat, InferredColumn, InferredSchema, InferredTy, RowCap, classify_text_cell,
    default_schema_name_from_path, read_csv_columnar_untyped, read_csv_file_untyped,
    read_jsonl_file_untyped, read_jsonl_reader_untyped, sanitize_col_name,
};
use crate::formats::parquet::{read_parquet_file_columnar_untyped, read_parquet_file_untyped};
use crate::formats::pii_scan::{ColumnPiiScanner, DEFAULT_PII_CONFIDENCE};
use crate::formats::time::parse_decimal_bigint_strict;
use crate::formats::xlsx::read_xlsx_file_untyped;
use crate::oracle::value::{TableRow, TableVal, Val, render_decimal, render_public_val};
use crate::vm::batch::BATCH_SIZE;
use crate::vm::ops::VmTable;

#[derive(Clone, Debug, Default)]
pub struct InstantLoadOpts {
    pub max_threads: Option<usize>,
    pub memory_limit: Option<usize>,
    pub format: Option<InferFormat>,
    pub sheet: Option<String>,
    pub hive_partitioning: Option<bool>,
    pub union_by_name: bool,
    pub stdin_bytes: Option<Vec<u8>>,
}

#[derive(Clone, Debug)]
pub enum SourceKind {
    SingleFile(PathBuf),
    Glob {
        pattern: String,
        files: Vec<PathBuf>,
    },
    Stdin,
    SqliteTable {
        db_path: PathBuf,
        table: String,
    },
    PostgresTable {
        uri: String,
        table: String,
    },
}

#[derive(Clone, Debug)]
pub struct LoadedSource {
    pub spec: String,
    pub kind: SourceKind,
    pub schema_name: String,
    pub inferred: InferredSchema,
    pub table: Arc<VmTable>,
}

#[must_use]
pub fn has_glob_meta(pattern: &str) -> bool {
    pattern.contains('*') || pattern.contains('?') || pattern.contains('[')
}

#[must_use]
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let p_segs: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
    let t_segs: Vec<&str> = text.split('/').filter(|s| !s.is_empty()).collect();
    match_segments(&p_segs, &t_segs)
}

fn match_segments(pat: &[&str], text: &[&str]) -> bool {
    if pat.is_empty() {
        return text.is_empty();
    }
    if pat[0] == "**" {
        if match_segments(&pat[1..], text) {
            return true;
        }
        return !text.is_empty() && match_segments(pat, &text[1..]);
    }
    if text.is_empty() {
        return false;
    }
    segment_match(pat[0], text[0]) && match_segments(&pat[1..], &text[1..])
}

fn segment_match(pat: &str, text: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let t: Vec<char> = text.chars().collect();
    seg_rec(&p, &t)
}

fn seg_rec(p: &[char], t: &[char]) -> bool {
    if p.is_empty() {
        return t.is_empty();
    }
    match p[0] {
        '*' => {
            if seg_rec(&p[1..], t) {
                return true;
            }
            !t.is_empty() && seg_rec(p, &t[1..])
        }
        '?' => !t.is_empty() && seg_rec(&p[1..], &t[1..]),
        '[' => {
            let Some(end) = p[1..].iter().position(|&c| c == ']') else {
                return !t.is_empty() && t[0] == '[' && seg_rec(&p[1..], &t[1..]);
            };
            if t.is_empty() {
                return false;
            }
            let class = &p[1..=end];
            let (neg, chars) = if class.first() == Some(&'!') || class.first() == Some(&'^') {
                (true, &class[1..])
            } else {
                (false, class)
            };
            let mut matched = false;
            let mut i = 0usize;
            while i < chars.len() {
                if i + 2 < chars.len() && chars[i + 1] == '-' {
                    if t[0] >= chars[i] && t[0] <= chars[i + 2] {
                        matched = true;
                    }
                    i += 3;
                } else {
                    if t[0] == chars[i] {
                        matched = true;
                    }
                    i += 1;
                }
            }
            if neg {
                matched = !matched;
            }
            matched && seg_rec(&p[end + 2..], &t[1..])
        }
        ch => !t.is_empty() && t[0] == ch && seg_rec(&p[1..], &t[1..]),
    }
}

/// Expand a glob pattern relative to `base_dir`, returning deterministic sorted file paths.
///
/// # Errors
/// Returns an error string if the root directory cannot be read or zero files match.
pub fn expand_glob(pattern: &str, base_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let norm = pattern.replace('\\', "/");
    let is_abs = norm.starts_with('/');
    let parts: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
    let first_meta = parts
        .iter()
        .position(|s| has_glob_meta(s))
        .unwrap_or(parts.len());

    let mut root = if is_abs {
        PathBuf::from("/")
    } else {
        base_dir.to_path_buf()
    };
    for part in &parts[..first_meta] {
        root.push(part);
    }
    let rel_pattern = parts[first_meta..].join("/");
    if rel_pattern.is_empty() {
        return if root.is_file() {
            Ok(vec![root])
        } else {
            Err(format!("glob `{pattern}` matched no files"))
        };
    }

    let mut candidates = Vec::new();
    collect_files_rec(&root, &root, &mut candidates)?;
    let mut matched: Vec<PathBuf> = candidates
        .into_iter()
        .filter(|(rel, _)| glob_match(&rel_pattern, rel))
        .map(|(_, full)| full)
        .collect();
    matched.sort();
    if matched.is_empty() {
        return Err(format!("glob `{pattern}` matched no files"));
    }
    Ok(matched)
}

fn collect_files_rec(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let rd = match fs::read_dir(dir) {
        Ok(r) => r,
        Err(e) if dir == root => return Err(format!("{}: {e}", dir.display())),
        Err(_) => return Ok(()),
    };
    for entry in rd.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if matches!(name_str.as_ref(), ".git" | "target" | "node_modules") {
                continue;
            }
            collect_files_rec(root, &path, out)?;
        } else if path.is_file()
            && let Ok(rel) = path.strip_prefix(root)
        {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            out.push((rel_str, path));
        }
    }
    Ok(())
}

/// Extract Hive-style `key=value` partition pairs from ancestor directory segments of `path`.
#[must_use]
pub fn extract_hive_partitions(path: &Path) -> Vec<(String, String)> {
    let mut parts = Vec::new();
    let Some(parent) = path.parent() else {
        return parts;
    };
    for comp in parent.components() {
        if let Component::Normal(os) = comp
            && let Some(s) = os.to_str()
            && let Some((k, v)) = s.split_once('=')
            && !k.is_empty()
            && !v.is_empty()
            && !k.contains(' ')
        {
            parts.push((sanitize_col_name(k, parts.len()), v.to_string()));
        }
    }
    parts
}

/// Parse `path.db::table` or `postgres://...::table` database table references.
#[must_use]
pub fn split_db_table_spec(spec: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = spec.rsplit_once("::")?;
    let table = rhs.trim();
    if lhs.is_empty() || table.is_empty() {
        return None;
    }
    let lower = lhs.to_ascii_lowercase();
    if lower.starts_with("postgres://")
        || lower.starts_with("postgresql://")
        || lower.starts_with("sqlite://")
        || lower.ends_with(".db")
        || lower.ends_with(".sqlite")
        || lower.ends_with(".sqlite3")
    {
        Some((lhs, table))
    } else {
        None
    }
}

/// Load a file, glob pattern, stdin (`-`), or direct SQLite/Postgres table into a typed,
/// sensitivity-scanned [`LoadedSource`].
///
/// # Errors
/// Returns an error string on I/O, glob, format, schema mismatch, or DB connection failures.
pub fn load_instant_source(
    spec: &str,
    base_dir: &Path,
    opts: &InstantLoadOpts,
) -> Result<LoadedSource, String> {
    load_instant_source_capped(spec, base_dir, opts, &|_| None)
}

pub fn load_instant_source_capped(
    spec: &str,
    base_dir: &Path,
    opts: &InstantLoadOpts,
    row_cap: RowCap<'_>,
) -> Result<LoadedSource, String> {
    load_instant_source_with_lock(spec, base_dir, opts, row_cap, None)
}

pub(crate) fn load_instant_source_with_lock(
    spec: &str,
    base_dir: &Path,
    opts: &InstantLoadOpts,
    row_cap: RowCap<'_>,
    lock: Option<&SchemaLockFile>,
) -> Result<LoadedSource, String> {
    if spec == "-" {
        let bytes = match &opts.stdin_bytes {
            Some(b) => b.clone(),
            None => {
                let mut buf = Vec::new();
                io::stdin()
                    .read_to_end(&mut buf)
                    .map_err(|e| format!("stdin read failed: {e}"))?;
                buf
            }
        };
        let fmt = opts.format.unwrap_or_else(|| sniff_text_format(&bytes));
        let stdin = || Ok(Cursor::new(&bytes));
        let (inferred, table) = match fmt {
            InferFormat::Jsonl => columnar(read_jsonl_reader_untyped(
                Cursor::new(&bytes),
                "Stdin",
                "stdin",
            )?),
            InferFormat::Tsv => read_csv_columnar_untyped(stdin, "Stdin", b'\t', "stdin", row_cap)?,
            InferFormat::Csv => read_csv_columnar_untyped(stdin, "Stdin", b',', "stdin", row_cap)?,
        };
        return Ok(LoadedSource {
            spec: spec.to_string(),
            kind: SourceKind::Stdin,
            schema_name: "Stdin".to_string(),
            inferred,
            table: Arc::new(table),
        });
    }

    if let Some((db_spec, table_name)) = split_db_table_spec(spec) {
        return load_db_table_source(spec, db_spec, table_name, base_dir, lock, None);
    }

    if has_glob_meta(spec) {
        let files = expand_glob(spec, base_dir)?;
        let schema_name = default_schema_name_from_path(&files[0]);
        let auto_hive = files.iter().any(|f| !extract_hive_partitions(f).is_empty());
        let use_hive = opts.hive_partitioning.unwrap_or(auto_hive);
        let (inferred, table) =
            columnar(load_and_merge_files(&files, &schema_name, opts, use_hive)?);
        return Ok(LoadedSource {
            spec: spec.to_string(),
            kind: SourceKind::Glob {
                pattern: spec.to_string(),
                files,
            },
            schema_name,
            inferred,
            table: Arc::new(table),
        });
    }

    let path = resolve_path(spec, base_dir);
    let schema_name = default_schema_name_from_path(&path);
    let (inferred, table) = if opts.hive_partitioning.unwrap_or(false) {
        let (mut inferred, mut rows) = load_single_file(&path, &schema_name, opts)?;
        append_hive_columns(&mut inferred, &mut rows, &extract_hive_partitions(&path));
        columnar((inferred, rows))
    } else {
        load_single_file_columnar(&path, &schema_name, opts, row_cap)?
    };
    Ok(LoadedSource {
        spec: spec.to_string(),
        kind: SourceKind::SingleFile(path),
        schema_name,
        inferred,
        table: Arc::new(table),
    })
}

fn columnar(loaded: (InferredSchema, TableVal)) -> (InferredSchema, VmTable) {
    let (inferred, rows) = loaded;
    (inferred, VmTable::from_table_val(&rows, BATCH_SIZE))
}

fn resolve_path(raw: &str, base_dir: &Path) -> PathBuf {
    let p = PathBuf::from(raw);
    if p.is_absolute() { p } else { base_dir.join(p) }
}

fn sniff_text_format(bytes: &[u8]) -> InferFormat {
    let text = String::from_utf8_lossy(bytes);
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('{') {
            return InferFormat::Jsonl;
        }
        if trimmed.contains('\t') && !trimmed.contains(',') {
            return InferFormat::Tsv;
        }
        return InferFormat::Csv;
    }
    InferFormat::Csv
}

enum FileKind {
    Delimited(u8),
    Parquet,
    Xlsx,
    Jsonl,
}

pub(crate) fn instant_csv_file(
    spec: &str,
    base_dir: &Path,
    opts: &InstantLoadOpts,
) -> Option<(PathBuf, u8)> {
    if spec == "-"
        || split_db_table_spec(spec).is_some()
        || has_glob_meta(spec)
        || opts.hive_partitioning == Some(true)
    {
        return None;
    }
    let path = resolve_path(spec, base_dir);
    match file_kind(&path, opts.format) {
        FileKind::Delimited(delimiter) => Some((path, delimiter)),
        FileKind::Parquet | FileKind::Xlsx | FileKind::Jsonl => None,
    }
}

fn file_kind(path: &Path, format: Option<InferFormat>) -> FileKind {
    let lower = strip_compression_ext(&path.to_string_lossy()).to_ascii_lowercase();
    match format {
        Some(InferFormat::Csv) => FileKind::Delimited(b','),
        Some(InferFormat::Tsv) => FileKind::Delimited(b'\t'),
        Some(InferFormat::Jsonl) => FileKind::Jsonl,
        None if lower.ends_with(".parquet") => FileKind::Parquet,
        None if lower.ends_with(".xlsx") => FileKind::Xlsx,
        None if lower.ends_with(".jsonl") || lower.ends_with(".ndjson") => FileKind::Jsonl,
        None if lower.ends_with(".tsv") => FileKind::Delimited(b'\t'),
        None => FileKind::Delimited(b','),
    }
}

fn load_single_file(
    path: &Path,
    schema_name: &str,
    opts: &InstantLoadOpts,
) -> Result<(InferredSchema, TableVal), String> {
    match file_kind(path, opts.format) {
        FileKind::Delimited(delim) => read_csv_file_untyped(path, schema_name, Some(delim)),
        FileKind::Parquet => read_parquet_file_untyped(path, schema_name),
        FileKind::Xlsx => read_xlsx_file_untyped(path, opts.sheet.as_deref(), schema_name),
        FileKind::Jsonl => read_jsonl_file_untyped(path, schema_name),
    }
}

fn load_single_file_columnar(
    path: &Path,
    schema_name: &str,
    opts: &InstantLoadOpts,
    row_cap: RowCap<'_>,
) -> Result<(InferredSchema, VmTable), String> {
    match file_kind(path, opts.format) {
        FileKind::Delimited(delim) => read_csv_columnar_untyped(
            || open_auto_decoded_file(path).map_err(|e| format!("{}: {e}", path.display())),
            schema_name,
            delim,
            &path.display().to_string(),
            row_cap,
        ),
        FileKind::Parquet => read_parquet_file_columnar_untyped(path, schema_name, row_cap),
        FileKind::Xlsx | FileKind::Jsonl => load_single_file(path, schema_name, opts).map(columnar),
    }
}

fn append_hive_columns(
    inferred: &mut InferredSchema,
    table: &mut TableVal,
    parts: &[(String, String)],
) {
    let existing: HashSet<String> = inferred.cols.iter().map(|c| c.name.clone()).collect();
    for (k, v) in parts {
        if existing.contains(k) {
            continue;
        }
        let inf_ty = classify_text_cell(v).unwrap_or(InferredTy::Text);
        let val = parse_hive_scalar(v, inf_ty);
        let mut col = InferredColumn::new(k.clone());
        col.ty = inf_ty;
        col.non_null_count = table.rows.len();
        let mut scanner = ColumnPiiScanner::new(k, 8);
        scanner.observe(v);
        let scan = scanner.finish();
        col.tags = scan
            .tag_names(DEFAULT_PII_CONFIDENCE)
            .into_iter()
            .map(str::to_string)
            .collect();
        col.pii_hint = !col.tags.is_empty();
        col.pii_findings = scan.findings;
        let tags = TagSet::of_list(col.tags.clone());
        table.cols.push(ColSpec {
            name: k.clone(),
            ty: inf_ty.to_scalar_ty(false),
            tags,
            bucketed: false,
            agg_kind: AggKind::Raw,
        });
        for row in &mut table.rows {
            row.cells.push(val.clone());
        }
        inferred.cols.push(col);
    }
}

fn parse_hive_scalar(raw: &str, ty: InferredTy) -> Val {
    match ty {
        InferredTy::Int => raw.trim().parse::<i64>().map_or_else(
            |_| Val::Text(raw.to_string()),
            |n| Val::Int(BigInt::from(n)),
        ),
        InferredTy::Decimal => parse_decimal_bigint_strict(raw.trim())
            .map_or_else(|_| Val::Text(raw.to_string()), Val::Decimal),
        InferredTy::Float => raw.trim().parse::<f64>().map_or_else(
            |_| Val::Text(raw.to_string()),
            |f| Val::Float(Float64::from_f64(f)),
        ),
        InferredTy::Bool => Val::Bool(raw.eq_ignore_ascii_case("true")),
        _ => Val::Text(raw.to_string()),
    }
}

fn load_and_merge_files(
    files: &[PathBuf],
    schema_name: &str,
    opts: &InstantLoadOpts,
    use_hive: bool,
) -> Result<(InferredSchema, TableVal), String> {
    let mut loaded: Vec<(InferredSchema, TableVal)> = Vec::with_capacity(files.len());
    for file in files {
        let (mut inf, mut tv) = load_single_file(file, schema_name, opts)?;
        if use_hive {
            let parts = extract_hive_partitions(file);
            append_hive_columns(&mut inf, &mut tv, &parts);
        }
        loaded.push((inf, tv));
    }

    if loaded.len() == 1 {
        return Ok(loaded.remove(0));
    }

    let mut ordered_names: Vec<String> = Vec::new();
    let mut col_meta: HashMap<String, InferredColumn> = HashMap::new();
    let first_names: Vec<String> = loaded[0].0.cols.iter().map(|c| c.name.clone()).collect();

    for (idx, (inf, _)) in loaded.iter().enumerate() {
        let names: Vec<String> = inf.cols.iter().map(|c| c.name.clone()).collect();
        if !opts.union_by_name && names != first_names {
            return Err(format!(
                "file `{}` columns {:?} do not match `{}` columns {:?} (pass `--union-by-name` to align differing schemas)",
                files[idx].display(),
                names,
                files[0].display(),
                first_names
            ));
        }
        for c in &inf.cols {
            if let Some(existing) = col_meta.get_mut(&c.name) {
                existing.ty = existing.ty.join(c.ty);
                existing.nullable |= c.nullable;
                existing.non_null_count += c.non_null_count;
                for t in &c.tags {
                    if !existing.tags.contains(t) {
                        existing.tags.push(t.clone());
                    }
                }
                existing.tags.sort();
                existing.pii_hint = !existing.tags.is_empty();
            } else {
                ordered_names.push(c.name.clone());
                let mut cloned = c.clone();
                if idx > 0 {
                    cloned.nullable = true;
                }
                col_meta.insert(c.name.clone(), cloned);
            }
        }
        for name in &ordered_names {
            if !names.contains(name)
                && let Some(existing) = col_meta.get_mut(name)
            {
                existing.nullable = true;
            }
        }
    }

    let merged_cols: Vec<InferredColumn> = ordered_names
        .iter()
        .filter_map(|n| col_meta.remove(n))
        .collect();
    let total_rows: usize = loaded.iter().map(|(_, tv)| tv.rows.len()).sum();
    let merged_inferred = InferredSchema {
        name: schema_name.to_string(),
        rows_sampled: total_rows,
        cols: merged_cols,
    };
    let merged_ty = merged_inferred.to_tagged_table_ty();

    let mut merged_rows = Vec::with_capacity(total_rows);
    for (_, tv) in loaded {
        let idx_map: HashMap<&str, usize> = tv
            .cols
            .iter()
            .enumerate()
            .map(|(i, c)| (c.name.as_str(), i))
            .collect();
        for row in tv.rows {
            let mut cells = Vec::with_capacity(merged_ty.cols.len());
            for col in &merged_ty.cols {
                let raw_cell = idx_map
                    .get(col.name.as_str())
                    .and_then(|&ci| row.cells.get(ci));
                cells.push(coerce_cell(raw_cell, &col.ty));
            }
            merged_rows.push(TableRow {
                cells,
                group_meta: None,
            });
        }
    }

    Ok((
        merged_inferred,
        TableVal {
            cols: merged_ty.cols,
            rows: merged_rows,
        },
    ))
}

fn coerce_cell(val: Option<&Val>, target: &ScalarTy) -> Val {
    match (val, target) {
        (None | Some(Val::OptNone), ScalarTy::Option(_)) => Val::OptNone,
        (Some(Val::OptSome(inner)), ScalarTy::Option(inner_ty)) => {
            Val::OptSome(Box::new(coerce_scalar(inner, inner_ty)))
        }
        (Some(v), ScalarTy::Option(inner_ty)) => Val::OptSome(Box::new(coerce_scalar(v, inner_ty))),
        (Some(Val::OptSome(inner)), other) => coerce_scalar(inner, other),
        (Some(v), other) => coerce_scalar(v, other),
        (None, _) => Val::Text(String::new()),
    }
}

fn coerce_scalar(v: &Val, target: &ScalarTy) -> Val {
    match (v, target) {
        (Val::Int(n), ScalarTy::Decimal) => {
            let scaled = n * &BigInt::from(crate::core::bigint::DEC_SCALE);
            Val::Decimal(scaled)
        }
        (Val::Int(n), ScalarTy::Float) => {
            Val::Float(Float64::from_f64(n.to_i64().unwrap_or(0) as f64))
        }
        (Val::Decimal(d), ScalarTy::Float) => {
            let f = render_decimal(d).parse::<f64>().unwrap_or(0.0);
            Val::Float(Float64::from_f64(f))
        }
        (other, ScalarTy::Text) => match other {
            Val::Text(s) => Val::Text(s.clone()),
            _ => Val::Text(render_public_val(other)),
        },
        (other, _) => other.clone(),
    }
}

fn same_db_identifier(a: &str, b: &str, dialect: SqlDialect) -> bool {
    a == b || (dialect == SqlDialect::Sqlite && a.eq_ignore_ascii_case(b))
}

pub(crate) fn load_instant_twin_source(
    spec: &str,
    base_dir: &Path,
    keys: &mut Vec<String>,
) -> Result<LoadedSource, String> {
    if let Some((db_spec, table)) = split_db_table_spec(spec) {
        load_db_table_source(spec, db_spec, table, base_dir, None, Some(keys))
    } else {
        load_instant_source(spec, base_dir, &InstantLoadOpts::default())
    }
}

fn database_unique_columns(
    conn: &mut dyn crate::db::DbConnection,
    table: &str,
) -> Result<Vec<String>, String> {
    let (sql, params) = match conn.dialect() {
        SqlDialect::Sqlite => (
            r#"SELECT min(info.name) AS name
               FROM pragma_index_list(?1) AS idx
               JOIN pragma_index_info(idx.name) AS info
               WHERE idx."unique" = 1 AND idx.partial = 0
               GROUP BY idx.name
               HAVING count(*) = 1 AND min(info.cid) >= 0"#,
            vec![SqlParam::Text(table.to_string())],
        ),
        SqlDialect::Postgres => {
            let (schema, table) = table.split_once('.').unwrap_or(("public", table));
            (
                "SELECT a.attname::text AS name FROM pg_catalog.pg_index i
                 JOIN pg_catalog.pg_class t ON t.oid = i.indrelid
                 JOIN pg_catalog.pg_namespace n ON n.oid = t.relnamespace
                 JOIN pg_catalog.pg_attribute a ON a.attrelid = t.oid AND a.attnum = i.indkey[0]
                 WHERE n.nspname = $1 AND t.relname = $2 AND i.indisunique AND i.indisvalid
                   AND i.indnkeyatts = 1 AND i.indpred IS NULL AND i.indexprs IS NULL",
                vec![
                    SqlParam::Text(schema.to_string()),
                    SqlParam::Text(table.to_string()),
                ],
            )
        }
    };
    let schema = TableTy {
        cols: vec![ColSpec {
            name: "name".to_string(),
            ty: ScalarTy::Text,
            tags: TagSet::empty(),
            bucketed: false,
            agg_kind: AggKind::Raw,
        }],
        ..TableTy::default()
    };
    let result = conn
        .query_rows(sql, &params, &schema)
        .map_err(|e| e.to_string())?;
    result
        .rows
        .into_iter()
        .map(|row| match row.cells.first() {
            Some(Val::Text(name)) => Ok(name.clone()),
            _ => Err("unique index metadata did not return a column name".to_string()),
        })
        .collect()
}

fn load_db_table_source(
    spec: &str,
    db_spec: &str,
    table_name: &str,
    base_dir: &Path,
    supplied_lock: Option<&SchemaLockFile>,
    twin_keys: Option<&mut Vec<String>>,
) -> Result<LoadedSource, String> {
    let lower = db_spec.to_ascii_lowercase();
    let (uri, kind) = if lower.starts_with("postgres://") || lower.starts_with("postgresql://") {
        (
            db_spec.to_string(),
            SourceKind::PostgresTable {
                uri: db_spec.to_string(),
                table: table_name.to_string(),
            },
        )
    } else {
        let raw_path = db_spec.strip_prefix("sqlite://").unwrap_or(db_spec);
        let db_path = resolve_path(raw_path, base_dir);
        let uri = format!(
            "sqlite://{}?mode=ro",
            percent_encode(&db_path.to_string_lossy(), true)
        );
        (
            uri,
            SourceKind::SqliteTable {
                db_path,
                table: table_name.to_string(),
            },
        )
    };

    let discovered;
    let lock = if supplied_lock.is_some() {
        supplied_lock
    } else {
        let source_dir = match &kind {
            SourceKind::SqliteTable { db_path, .. } => db_path.parent().unwrap_or(base_dir),
            _ => base_dir,
        };
        let find = |dir: &Path| {
            discover_schema_lock(dir)
                .map_err(|e| format!("cannot discover schema.lock from `{}`: {e}", dir.display()))
        };
        let path = match find(source_dir)? {
            None if source_dir != base_dir => find(base_dir)?,
            path => path,
        };
        discovered = path.as_deref().map(load_schema_lock).transpose()?;
        discovered.as_ref()
    };

    let mut conn = open_connection(&uri).map_err(|e| e.to_string())?;
    let locked = conn.introspect_schema("Db").map_err(|e| e.to_string())?;
    let dialect = locked.dialect;
    let tbl = locked
        .tables
        .iter()
        .find(|t| same_db_identifier(&t.name, table_name, dialect))
        .ok_or_else(|| {
            let names: Vec<&str> = locked.tables.iter().map(|t| t.name.as_str()).collect();
            format!(
                "table `{table_name}` not found in `{db_spec}` (available: {})",
                names.join(", ")
            )
        })?;

    let mut expected_cols = Vec::with_capacity(tbl.cols.len());
    let mut select_list = Vec::with_capacity(tbl.cols.len());
    // A direct URI does not always identify a logical lock database. If multiple
    // entries could apply, retain their union rather than dropping a declared tag.
    let locked_tables: Vec<_> = lock
        .into_iter()
        .flat_map(|lock| &lock.dbs)
        .filter(|db| db.dialect == dialect)
        .flat_map(|db| &db.tables)
        .filter(|t| same_db_identifier(&t.name, &tbl.name, dialect))
        .collect();
    for c in &tbl.cols {
        let base_ty = c.ty.clone();
        let scalar = if c.nullable {
            ScalarTy::Option(Box::new(base_ty))
        } else {
            base_ty
        };
        expected_cols.push(ColSpec {
            name: sanitize_col_name(&c.name, expected_cols.len()),
            ty: scalar,
            tags: locked_tables
                .iter()
                .flat_map(|table| &table.cols)
                .filter(|col| same_db_identifier(&col.name, &c.name, dialect))
                .fold(TagSet::empty(), |tags, col| tags.union(&col.tags)),
            bucketed: false,
            agg_kind: AggKind::Raw,
        });
        select_list.push(quote_sql_ident(&c.name));
    }
    if let Some(keys) = twin_keys {
        let unique_cols = database_unique_columns(conn.as_mut(), &tbl.name)?;
        for (raw, canonical) in tbl.cols.iter().zip(&expected_cols) {
            if raw.pk
                || locked_tables
                    .iter()
                    .flat_map(|table| &table.cols)
                    .any(|col| col.pk && same_db_identifier(&col.name, &raw.name, dialect))
                || unique_cols
                    .iter()
                    .any(|name| same_db_identifier(name, &raw.name, dialect))
            {
                keys.push(canonical.name.clone());
            }
        }
    }
    let expected = TableTy {
        cols: expected_cols,
        ..TableTy::default()
    };
    let sql = format!(
        "SELECT {} FROM {}",
        select_list.join(", "),
        conn.resolve_table_sql_ref(&tbl.name)
    );
    let mut tv = conn
        .query_rows(&sql, &[], &expected)
        .map_err(|e| e.to_string())?;

    let mut inf_cols = Vec::with_capacity(tv.cols.len());
    for (ci, col) in tv.cols.iter_mut().enumerate() {
        let mut scanner = ColumnPiiScanner::new(&col.name, 2048);
        let mut non_null = 0usize;
        for row in &tv.rows {
            if let Some(cell) = row.cells.get(ci) {
                match cell {
                    Val::OptNone => {}
                    other => {
                        non_null += 1;
                        let s = render_public_val(other);
                        scanner.observe(&s);
                    }
                }
            }
        }
        let scan = scanner.finish();
        let inferred_tags = TagSet::of_list(
            scan.tag_names(DEFAULT_PII_CONFIDENCE)
                .into_iter()
                .map(str::to_string)
                .collect(),
        );
        col.tags = expected.cols[ci].tags.union(&inferred_tags);
        let mut ic = InferredColumn::new(col.name.clone());
        ic.ty = scalar_to_inferred(&col.ty);
        ic.nullable = col.ty.is_option();
        ic.non_null_count = non_null;
        ic.pii_hint = !col.tags.is_empty();
        ic.tags = col.tags.elems().to_vec();
        ic.pii_findings = scan.findings;
        inf_cols.push(ic);
    }

    let schema_name = table_name_to_cap(table_name);
    let inferred = InferredSchema {
        name: schema_name.clone(),
        rows_sampled: tv.rows.len(),
        cols: inf_cols,
    };
    Ok(LoadedSource {
        spec: spec.to_string(),
        kind,
        schema_name,
        inferred,
        table: Arc::new(VmTable::from_table_val(&tv, BATCH_SIZE)),
    })
}

fn scalar_to_inferred(ty: &ScalarTy) -> InferredTy {
    match ty {
        ScalarTy::Option(inner) => scalar_to_inferred(inner),
        ScalarTy::Bool => InferredTy::Bool,
        ScalarTy::Int => InferredTy::Int,
        ScalarTy::Decimal => InferredTy::Decimal,
        ScalarTy::Float => InferredTy::Float,
        ScalarTy::Date => InferredTy::Date,
        ScalarTy::Timestamp => InferredTy::Timestamp,
        ScalarTy::Bytes => InferredTy::Bytes,
        ScalarTy::Text | ScalarTy::Duration | ScalarTy::Unit | ScalarTy::Data(_) => {
            InferredTy::Text
        }
    }
}

fn table_name_to_cap(raw: &str) -> String {
    let mut out = String::new();
    for part in raw.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for ch in chars {
                out.push(ch.to_ascii_lowercase());
            }
        }
    }
    if out.is_empty() || !out.as_bytes()[0].is_ascii_uppercase() {
        "TableRow".to_string()
    } else {
        out
    }
}

/// Summarize sorted unique tag names present across all columns of a loaded table.
#[must_use]
pub fn table_sensitivity_summary(cols: &[ColSpec]) -> Vec<String> {
    let mut tags: BTreeMap<String, ()> = BTreeMap::new();
    for c in cols {
        for t in c.tags.elems() {
            tags.insert(t.clone(), ());
        }
    }
    tags.into_keys().collect()
}

pub(crate) fn load_csv_preview(
    spec: &str,
    base_dir: &Path,
    opts: &InstantLoadOpts,
    preview_rows: usize,
) -> Option<Result<(LoadedSource, usize), String>> {
    use crate::formats::csv::{CsvScanOptions, scan_csv_chunks};
    use crate::formats::infer::{INSTANT_SAMPLE_ROWS, TAG_SCAN_VALUES, infer_csv_sample};
    use crate::vm::morsel::MorselPool;

    let (path, delimiter) = instant_csv_file(spec, base_dir, opts)?;
    let schema_name = default_schema_name_from_path(&path);
    let open = || open_auto_decoded_file(&path).map_err(|e| format!("{}: {e}", path.display()));
    let mut inferred = infer_csv_sample(
        open().ok()?,
        &schema_name,
        delimiter,
        INSTANT_SAMPLE_ROWS,
        TAG_SCAN_VALUES,
    )
    .ok()??;
    let pool = match MorselPool::new(opts.max_threads) {
        Ok(pool) => pool,
        Err(e) => return Some(Err(e.to_string())),
    };
    for _ in 0..2 {
        let schema = inferred.to_tagged_table_ty();
        let projection: Vec<_> = if preview_rows == 0 {
            Vec::new()
        } else {
            schema.cols.iter().map(|col| col.name.clone()).collect()
        };
        let types: Vec<_> = inferred.cols.iter().map(|c| (c.ty, c.nullable)).collect();
        let mut new_types = types.clone();
        let mut count = 0;
        let mut remaining = preview_rows;
        let mut batches = Vec::new();
        let reader = open().ok()?;
        let result = scan_csv_chunks(
            reader,
            (&schema).into(),
            &projection,
            CsvScanOptions {
                delimiter,
                batch_size: BATCH_SIZE,
                read: Default::default(),
                collect_bad: false,
            },
            &pool,
            Some(types.clone()),
            move |table, _, changed| (table, changed),
            |(table, changed)| {
                if let Some(changed) = changed {
                    for ((ty, nullable), (worker_ty, worker_nullable)) in
                        new_types.iter_mut().zip(changed)
                    {
                        *ty = ty.join(worker_ty);
                        *nullable |= worker_nullable;
                    }
                }
                count += table.total_rows();
                if remaining > 0 {
                    let preview = table.slice_first(remaining);
                    remaining -= preview.total_rows();
                    batches.extend(preview.batches);
                }
                Ok(())
            },
        );
        if let Err(e) = result {
            return Some(Err(e));
        }
        if types == new_types {
            let table = Arc::new(VmTable {
                cols: schema.cols,
                batches,
            });
            return Some(Ok((
                LoadedSource {
                    spec: spec.to_string(),
                    kind: SourceKind::SingleFile(path),
                    schema_name,
                    inferred,
                    table,
                },
                count,
            )));
        }
        for (col, (ty, nullable)) in inferred.cols.iter_mut().zip(new_types) {
            col.ty = ty;
            col.nullable = nullable;
        }
    }
    None
}

pub(crate) fn large_csv_source(spec: &str, base_dir: &Path) -> bool {
    instant_csv_file(spec, base_dir, &InstantLoadOpts::default())
        .and_then(|(path, _)| fs::metadata(path).ok())
        .is_some_and(|meta| meta.is_file() && meta.len() >= 32 * 1024 * 1024)
}

pub(crate) fn visit_inferred_csv(
    source: &LoadedSource,
    threads: Option<usize>,
    visit: impl FnMut(VmTable) -> Result<(), String>,
) -> Result<(), String> {
    let projection = source
        .table
        .cols
        .iter()
        .map(|col| col.name.clone())
        .collect::<Vec<_>>();
    visit_projected_csv(source, &projection, threads, visit)
}

pub(crate) fn visit_projected_csv(
    source: &LoadedSource,
    projection: &[String],
    threads: Option<usize>,
    mut visit: impl FnMut(VmTable) -> Result<(), String>,
) -> Result<(), String> {
    use crate::formats::csv::{CsvScanOptions, scan_csv_chunks};
    use crate::vm::morsel::MorselPool;

    let SourceKind::SingleFile(path) = &source.kind else {
        return Err("expected a CSV file".to_string());
    };
    let FileKind::Delimited(delimiter) = file_kind(path, None) else {
        return Err("expected a CSV file".to_string());
    };
    let schema = source.inferred.to_tagged_table_ty();
    let types = source
        .inferred
        .cols
        .iter()
        .map(|c| (c.ty, c.nullable))
        .collect::<Vec<_>>();
    let pool = MorselPool::new(threads).map_err(|e| e.to_string())?;
    let reader = open_auto_decoded_file(path).map_err(|e| e.to_string())?;
    scan_csv_chunks(
        reader,
        (&schema).into(),
        projection,
        CsvScanOptions {
            delimiter,
            batch_size: BATCH_SIZE,
            read: Default::default(),
            collect_bad: false,
        },
        &pool,
        Some(types.clone()),
        |table, _, inferred| (table, inferred),
        |(table, inferred)| {
            if inferred.as_ref() != Some(&types) {
                return Err(format!(
                    "{} changed while it was being read",
                    path.display()
                ));
            }
            visit(table)
        },
    )
}
