#![forbid(unsafe_code)]

use crate::formats::compress::StreamDecoder;
use crate::formats::csv::CsvReader;
use crate::formats::fs_safe::HostFs;
use crate::formats::parquet::reader::read_parquet_metadata;
use crate::formats::{FileFormat, detect_file_format};
use crate::runtime::schema_sync::{
    select_synced_columns, validate_catalog_name, validate_person_id_not_weakened,
};
use dana_core::host::lock::{ColLock, EntryLock, NativeType, SchemaLock};
use dana_core::host::lock_fmt::merge_entry_preserving_floors;
use dana_core::host::policy::Policy;
use dana_core::host::{is_valid_rel_path, sanitize_display};
use dana_core::ir::{Base, Target, Trust};
use parquet::basic::{
    ConvertedType, DecimalType, IntType, LogicalType, Repetition, TimeUnit, TimestampType,
    Type as PhysicalType,
};
use parquet::schema::types::Type as SchemaType;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::BufReader;
use std::path::Path;

pub(crate) fn sync_file_entries(
    root: &Path,
    files: &[String],
    dirs: &[String],
    existing_lock: Option<&SchemaLock>,
    policy: Option<&Policy>,
    result: &mut SchemaLock,
    notices: &mut Vec<String>,
) -> Result<(), String> {
    let host_fs = HostFs::new(root)?;
    let rel_paths = collect_sync_file_paths(&host_fs, files, dirs)?;
    let mut synced = 0usize;
    for rel in rel_paths {
        if !file_permitted_by_policy(policy, &rel)? {
            continue;
        }
        let prev = existing_lock.and_then(|l| l.files.get(&rel));
        let entry = sync_single_file(&host_fs, &rel, prev, notices)?;
        result.files.insert(rel, entry);
        synced += 1;
    }
    if synced == 0 {
        return Err("schema-sync found no eligible files under --root".into());
    }
    Ok(())
}

fn file_permitted_by_policy(policy: Option<&Policy>, rel: &str) -> Result<bool, String> {
    let Some(pol) = policy else {
        return Ok(true);
    };
    let target = Target::File(rel.to_owned());
    let can_read = pol.resolve_read_tags(&target)?.is_some();
    let can_write = pol.resolve_write_tags(&target)?.is_some();
    Ok(can_read || can_write)
}

fn collect_sync_file_paths(
    host_fs: &HostFs,
    files: &[String],
    dirs: &[String],
) -> Result<Vec<String>, String> {
    let mut collected: BTreeSet<String> = BTreeSet::new();
    for rel in files {
        if !is_valid_rel_path(rel) {
            return Err(format!(
                "invalid relative file path '{}' for --file",
                sanitize_display(rel)
            ));
        }
        collected.insert(rel.clone());
    }
    for dir in dirs {
        scan_sync_dir(host_fs, dir, &mut collected)?;
    }
    Ok(collected.into_iter().collect())
}

fn scan_sync_dir(host_fs: &HostFs, dir: &str, out: &mut BTreeSet<String>) -> Result<(), String> {
    let abs_dir = resolve_sync_dir_no_symlinks(host_fs.root(), dir)?;
    let read_dir = fs::read_dir(&abs_dir)
        .map_err(|e| format!("failed to read directory '{}': {e}", sanitize_display(dir)))?;
    let mut names: Vec<String> = Vec::new();
    for item in read_dir {
        let entry =
            item.map_err(|e| format!("failed to iterate '{}': {e}", sanitize_display(dir)))?;
        let meta = fs::symlink_metadata(entry.path())
            .map_err(|e| format!("failed to stat entry in '{}': {e}", sanitize_display(dir)))?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            continue;
        }
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        let rel = if dir == "." {
            name
        } else {
            format!("{dir}/{name}")
        };
        if !is_valid_rel_path(&rel) {
            continue;
        }
        if matches!(
            detect_file_format(&rel),
            Ok((FileFormat::Csv | FileFormat::Tsv | FileFormat::Parquet, _))
        ) {
            names.push(rel);
        }
    }
    names.sort();
    out.extend(names);
    Ok(())
}

fn resolve_sync_dir_no_symlinks(root: &Path, dir: &str) -> Result<std::path::PathBuf, String> {
    if dir == "." {
        return Ok(root.to_path_buf());
    }
    if !is_valid_rel_path(dir) {
        return Err(format!(
            "invalid relative directory '{}' for --dir",
            sanitize_display(dir)
        ));
    }
    let mut cur = root.to_path_buf();
    for seg in dir.split('/') {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|e| {
            format!(
                "missing or inaccessible directory '{}': {e}",
                sanitize_display(dir)
            )
        })?;
        if meta.file_type().is_symlink() {
            return Err(format!("symlink forbidden at '{}'", sanitize_display(dir)));
        }
        if !meta.is_dir() {
            return Err(format!(
                "path '{}' is not a directory",
                sanitize_display(dir)
            ));
        }
    }
    Ok(cur)
}

fn sync_single_file(
    host_fs: &HostFs,
    rel: &str,
    prev: Option<&EntryLock>,
    notices: &mut Vec<String>,
) -> Result<EntryLock, String> {
    let (fmt, comp) = detect_file_format(rel)?;
    match fmt {
        FileFormat::Csv => sync_delimited_file(host_fs, rel, b',', comp, prev, notices),
        FileFormat::Tsv => sync_delimited_file(host_fs, rel, b'\t', comp, prev, notices),
        FileFormat::Parquet => sync_parquet_file(host_fs, rel, prev, notices),
        FileFormat::Json | FileFormat::Jsonl => Err(format!(
            "schema-sync for files supports CSV, TSV, and Parquet header/footer metadata only; '{}' has no header schema",
            sanitize_display(rel)
        )),
    }
}

fn sync_delimited_file(
    host_fs: &HostFs,
    rel: &str,
    delimiter: u8,
    comp: crate::formats::compress::CompressionKind,
    prev: Option<&EntryLock>,
    notices: &mut Vec<String>,
) -> Result<EntryLock, String> {
    let (file, _, _) = host_fs.open_read(rel)?;
    let decoder = StreamDecoder::with_kind(file, comp)
        .map_err(|e| format!("failed to open '{}': {e}", sanitize_display(rel)))?;
    let mut csv = CsvReader::new(BufReader::with_capacity(16 * 1024, decoder), delimiter);
    let Some(header) = csv
        .next_record(0)
        .map_err(|e| format!("failed to read header of '{}': {e}", sanitize_display(rel)))?
    else {
        return Err(format!(
            "file '{}' is empty (missing header row)",
            sanitize_display(rel)
        ));
    };
    if header.is_empty() {
        return Err(format!(
            "file '{}' has an empty header row",
            sanitize_display(rel)
        ));
    }
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut cols: Vec<ColLock> = Vec::with_capacity(header.len());
    for field in header {
        let name = field.text;
        if name.is_empty() {
            return Err(format!(
                "file '{}' contains an empty header column name",
                sanitize_display(rel)
            ));
        }
        validate_catalog_name("column", &name)?;
        if !seen.insert(name.clone()) {
            return Err(format!(
                "file '{}' contains duplicate header column '{}'",
                sanitize_display(rel),
                sanitize_display(&name)
            ));
        }
        let col = if let Some(old) = prev.and_then(|p| p.col(&name)) {
            old.clone()
        } else {
            ColLock {
                name,
                native_type: NativeType::Text,
                base: Base::Text,
                nullable: true,
                tags: Vec::new(),
                trust_override: None,
                person_id: false,
                non_additive: false,
            }
        };
        cols.push(col);
    }
    if let Some(p) = prev {
        for old_col in &p.columns {
            if !seen.contains(&old_col.name) {
                notices.push(format!(
                    "notice: dropped missing header column '{}.{}'",
                    sanitize_display(rel),
                    sanitize_display(&old_col.name)
                ));
            }
        }
    }
    let proposed = EntryLock {
        row: Vec::new(),
        row_trust: Trust::Trusted,
        order: Vec::new(),
        order_trust: Trust::Trusted,
        columns: cols,
        keys: prev.map(|p| p.keys.clone()).unwrap_or_default(),
    };
    Ok(merge_entry_preserving_floors(prev, proposed))
}

fn sync_parquet_file(
    host_fs: &HostFs,
    rel: &str,
    prev: Option<&EntryLock>,
    notices: &mut Vec<String>,
) -> Result<EntryLock, String> {
    let (file, _, _) = host_fs.open_read(rel)?;
    let meta = read_parquet_metadata(file)?;
    let root = meta.file_metadata().schema();
    if !root.is_group() {
        return Err(format!(
            "Parquet file '{}' does not have a root schema group",
            sanitize_display(rel)
        ));
    }
    let mut live_supported: BTreeMap<String, ColLock> = BTreeMap::new();
    let mut live_order: Vec<String> = Vec::new();
    for child in root.get_fields() {
        let name = child.name().to_owned();
        validate_catalog_name("column", &name)?;
        let Some((native, nullable)) = parquet_node_to_native(child) else {
            notices.push(format!(
                "notice: skipped unsupported Parquet column '{}.{}'",
                sanitize_display(rel),
                sanitize_display(&name)
            ));
            continue;
        };
        if live_supported.contains_key(&name) {
            return Err(format!(
                "Parquet file '{}' contains duplicate column '{}'",
                sanitize_display(rel),
                sanitize_display(&name)
            ));
        }
        live_order.push(name.clone());
        live_supported.insert(
            name.clone(),
            ColLock {
                name,
                native_type: native,
                base: native.base(),
                nullable,
                tags: Vec::new(),
                trust_override: None,
                person_id: false,
                non_additive: false,
            },
        );
    }
    let cols = select_synced_columns("Parquet", rel, prev, live_supported, live_order, notices)?;
    let proposed = EntryLock {
        row: Vec::new(),
        row_trust: Trust::Trusted,
        order: Vec::new(),
        order_trust: Trust::Trusted,
        columns: cols,
        keys: prev.map(|p| p.keys.clone()).unwrap_or_default(),
    };
    validate_person_id_not_weakened("Parquet", rel, prev, &proposed)?;
    Ok(merge_entry_preserving_floors(prev, proposed))
}

fn parquet_node_to_native(node: &SchemaType) -> Option<(NativeType, bool)> {
    if node.is_group() {
        return None;
    }
    let info = node.get_basic_info();
    if info.has_repetition() && info.repetition() == Repetition::REPEATED {
        return None;
    }
    let nullable = !info.has_repetition() || info.repetition() != Repetition::REQUIRED;
    let pt = node.get_physical_type();
    let lt = info.logical_type_ref();
    let ct = info.converted_type();
    let native = match (pt, lt, ct) {
        (PhysicalType::BOOLEAN, None, ConvertedType::NONE) => NativeType::Boolean,
        (PhysicalType::FLOAT, None, ConvertedType::NONE) => NativeType::Real,
        (PhysicalType::DOUBLE, None, ConvertedType::NONE) => NativeType::Double,
        (PhysicalType::INT32, Some(LogicalType::Date), _)
        | (PhysicalType::INT32, None, ConvertedType::DATE) => NativeType::Date,
        (
            PhysicalType::INT32,
            None
            | Some(LogicalType::Integer(IntType {
                bit_width: 8 | 16 | 32,
                ..
            })),
            ConvertedType::NONE
            | ConvertedType::INT_8
            | ConvertedType::INT_16
            | ConvertedType::INT_32
            | ConvertedType::UINT_8
            | ConvertedType::UINT_16
            | ConvertedType::UINT_32,
        ) => NativeType::Integer,
        (
            PhysicalType::INT64,
            None | Some(LogicalType::Integer(IntType { bit_width: 64, .. })),
            ConvertedType::NONE | ConvertedType::INT_64 | ConvertedType::UINT_64,
        ) => NativeType::Bigint,
        (
            PhysicalType::INT64,
            Some(LogicalType::Timestamp(TimestampType {
                unit: TimeUnit::MICROS | TimeUnit::MILLIS | TimeUnit::NANOS,
                ..
            })),
            _,
        )
        | (
            PhysicalType::INT64,
            None,
            ConvertedType::TIMESTAMP_MICROS | ConvertedType::TIMESTAMP_MILLIS,
        ) => NativeType::Timestamptz,
        (PhysicalType::BYTE_ARRAY, Some(LogicalType::String), _)
        | (PhysicalType::BYTE_ARRAY, None, ConvertedType::UTF8) => NativeType::Text,
        (PhysicalType::BYTE_ARRAY, None, ConvertedType::NONE) => NativeType::Blob,
        (
            PhysicalType::INT32
            | PhysicalType::INT64
            | PhysicalType::BYTE_ARRAY
            | PhysicalType::FIXED_LEN_BYTE_ARRAY,
            Some(LogicalType::Decimal(DecimalType { scale, .. })),
            _,
        ) if (0..=18).contains(scale) => NativeType::Numeric,
        (
            PhysicalType::INT32
            | PhysicalType::INT64
            | PhysicalType::BYTE_ARRAY
            | PhysicalType::FIXED_LEN_BYTE_ARRAY,
            None,
            ConvertedType::DECIMAL,
        ) if (0..=18).contains(&node.get_scale()) => NativeType::Numeric,
        _ => return None,
    };
    Some((native, nullable))
}
