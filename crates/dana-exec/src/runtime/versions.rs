#![forbid(unsafe_code)]

use crate::formats::fs_safe::{FileIdentity, HostFs, open_readonly_nofollow};
use dana_core::frontend::json::Json;
use dana_core::host::lock::SchemaLock;
use dana_core::host::lock_fmt::format_lock;
use dana_core::host::policy::{Policy, ReleaseTarget};
use dana_core::host::{is_supported_file_path, is_valid_digest_hex};
use dana_core::ir::fixtures::sink_steps;
use dana_core::ir::sha256::{Sha256, sha256};
use dana_core::ir::{Adapter, Program, Target, hex, quote};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

const MAX_MANIFEST_BYTES: u64 = 16 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum InputVersion {
    File {
        path: String,
        sha256: String,
        bytes: u64,
    },
    Db {
        conn: String,
        table: String,
        identity: String,
        snapshot: String,
    },
}

impl InputVersion {
    #[must_use]
    pub fn to_json(&self) -> Json {
        match self {
            Self::File {
                path,
                sha256,
                bytes,
            } => Json::Object(vec![
                ("kind".into(), Json::String("file".into())),
                ("path".into(), Json::String(path.clone())),
                ("sha256".into(), Json::String(sha256.clone())),
                ("bytes".into(), Json::Number(bytes.to_string())),
            ]),
            Self::Db {
                conn,
                table,
                identity,
                snapshot,
            } => Json::Object(vec![
                ("kind".into(), Json::String("db".into())),
                ("conn".into(), Json::String(conn.clone())),
                ("table".into(), Json::String(table.clone())),
                ("identity".into(), Json::String(identity.clone())),
                ("snapshot".into(), Json::String(snapshot.clone())),
            ]),
        }
    }

    pub fn from_json(val: &Json) -> Result<Self, String> {
        let kind = req_str(val, "kind")?;
        match kind.as_str() {
            "file" => {
                let path = req_str(val, "path")?;
                let sha256 = req_str(val, "sha256")?;
                if !is_valid_digest_hex(&sha256) {
                    return Err("invalid sha256 in ledger input_versions".into());
                }
                let bytes = req_u64(val, "bytes")?;
                Ok(Self::File {
                    path,
                    sha256,
                    bytes,
                })
            }
            "db" => Ok(Self::Db {
                conn: req_str(val, "conn")?,
                table: req_str(val, "table")?,
                identity: req_str(val, "identity")?,
                snapshot: req_str(val, "snapshot")?,
            }),
            _ => Err(format!("unknown input_versions kind '{kind}'")),
        }
    }
}

fn req_str(obj: &Json, key: &str) -> Result<String, String> {
    match obj.obj_get(key) {
        Some(Json::String(s)) => Ok(s.clone()),
        _ => Err(format!("missing or invalid string field '{key}'")),
    }
}

fn req_u64(obj: &Json, key: &str) -> Result<u64, String> {
    match obj.obj_get(key) {
        Some(Json::Number(n)) => n
            .parse::<u64>()
            .map_err(|_| format!("invalid integer field '{key}'")),
        _ => Err(format!("missing or invalid integer field '{key}'")),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileInputPin {
    pub identity: FileIdentity,
    pub sha256: String,
    pub bytes: u64,
}

pub fn sha256_reader<R: Read>(mut reader: R) -> Result<(String, u64), String> {
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    let mut total: u64 = 0;
    loop {
        let n = reader
            .read(&mut buf)
            .map_err(|e| format!("failed to read bytes for hashing: {e}"))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        total = total.saturating_add(n as u64);
    }
    Ok((hex(&hasher.finalize()), total))
}

pub fn sha256_file_nofollow(path: &Path) -> Result<(String, u64), String> {
    let file = open_readonly_nofollow(path)?;
    sha256_reader(file)
}

#[must_use]
pub fn hash_policy_raw_snapshots(snapshots: &[Vec<u8>]) -> String {
    match snapshots {
        [] => hex(&sha256(b"")),
        [single] => hex(&sha256(single)),
        many => {
            let mut hasher = Sha256::new();
            for raw in many {
                hasher.update(&(raw.len() as u64).to_le_bytes());
                hasher.update(raw);
            }
            hex(&hasher.finalize())
        }
    }
}

#[must_use]
pub fn canonical_policy_fallback_sha256(policy: &Policy) -> String {
    let mut out = String::new();
    out.push_str("min_group_size=");
    out.push_str(&policy.min_group_size.to_string());
    out.push('\n');
    out.push_str("forbid_manual_declassify=");
    out.push_str(if policy.forbid_manual_declassify {
        "true\n"
    } else {
        "false\n"
    });
    for (label, map) in [
        ("read", &policy.read),
        ("write", &policy.write),
        ("export", &policy.export),
    ] {
        for (target, tags) in map {
            out.push_str(label);
            out.push(':');
            push_target_key(&mut out, target);
            out.push('=');
            for t in tags {
                out.push_str(&quote(t));
                out.push(',');
            }
            out.push('\n');
        }
    }
    for (idx, layer) in policy.file_layers.iter().enumerate() {
        for (label, map) in [
            ("read", &layer.read),
            ("write", &layer.write),
            ("export", &layer.export),
        ] {
            for (target, tags) in map {
                out.push_str("layer:");
                out.push_str(&idx.to_string());
                out.push(':');
                out.push_str(label);
                out.push(':');
                push_target_key(&mut out, target);
                out.push('=');
                for t in tags {
                    out.push_str(&quote(t));
                    out.push(',');
                }
                out.push('\n');
            }
        }
    }
    for s in &policy.secrets {
        out.push_str("secret:");
        out.push_str(&quote(s));
        out.push('\n');
    }
    for (k, v) in &policy.releases {
        out.push_str("release:");
        out.push_str(&k.digest);
        out.push(':');
        match &k.target {
            ReleaseTarget::SinkPlan { sink, plan } => {
                out.push_str("sink:");
                out.push_str(&quote(sink));
                out.push(':');
                out.push_str(&plan.to_string());
            }
            ReleaseTarget::UnattachedPlan(plan) => {
                out.push_str("plan:");
                out.push_str(&plan.to_string());
            }
        }
        out.push(':');
        out.push_str(&quote(&k.reason));
        out.push('=');
        for c in &v.coarser {
            out.push_str(&quote(c));
            out.push(',');
        }
        out.push('|');
        for t in &v.tags {
            out.push_str(&quote(t));
            out.push(',');
        }
        out.push('\n');
    }
    for (bt, limit) in &policy.release_budgets {
        out.push_str("budget:");
        out.push_str(&bt.canonical_key());
        out.push('=');
        out.push_str(&limit.to_string());
        out.push('\n');
    }
    hex(&sha256(out.as_bytes()))
}

fn push_target_key(out: &mut String, target: &Target) {
    match target {
        Target::File(path) => {
            out.push_str("file:");
            out.push_str(&quote(path));
        }
        Target::Db(conn, table) => {
            out.push_str("db:");
            out.push_str(&quote(conn));
            out.push(':');
            out.push_str(&quote(table));
        }
    }
}

#[must_use]
pub fn canonical_lock_fallback_sha256(lock: &SchemaLock) -> String {
    hex(&sha256(format_lock(lock).as_bytes()))
}

pub fn parse_input_manifest(path: &Path) -> Result<BTreeMap<String, String>, String> {
    let file = open_readonly_nofollow(path)?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat input manifest '{}': {e}", path.display()))?;
    if meta.len() > MAX_MANIFEST_BYTES {
        return Err("input manifest exceeds 16 MiB limit".into());
    }
    let mut raw = Vec::new();
    file.take(MAX_MANIFEST_BYTES + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("failed to read input manifest '{}': {e}", path.display()))?;
    if raw.len() as u64 > MAX_MANIFEST_BYTES {
        return Err("input manifest exceeds 16 MiB limit".into());
    }
    let text =
        String::from_utf8(raw).map_err(|_| "input manifest must be valid UTF-8".to_owned())?;
    let mut entries = BTreeMap::new();
    for (idx, raw_line) in text.split('\n').enumerate() {
        let line_no = idx + 1;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.trim().is_empty() {
            continue;
        }
        if line.len() < 66 {
            return Err(format!(
                "invalid input manifest entry at line {line_no}: expected '<64-hex>  <rel-path>'"
            ));
        }
        let digest = &line[..64];
        if !is_valid_digest_hex(digest) {
            return Err(format!(
                "invalid SHA-256 digest in input manifest at line {line_no}"
            ));
        }
        let rest = &line[64..];
        let path_part = rest
            .strip_prefix("  ")
            .or_else(|| rest.strip_prefix(' '))
            .or_else(|| rest.strip_prefix('\t'))
            .ok_or_else(|| {
                format!("expected whitespace separator in input manifest at line {line_no}")
            })?;
        let rel = path_part.trim_start_matches([' ', '\t']);
        if !is_supported_file_path(rel) {
            return Err(format!(
                "invalid or unsafe relative path in input manifest at line {line_no}"
            ));
        }
        if entries.insert(rel.to_owned(), digest.to_owned()).is_some() {
            return Err(format!(
                "duplicate path '{rel}' in input manifest at line {line_no}"
            ));
        }
    }
    if entries.is_empty() {
        return Err("input manifest contains no entries".into());
    }
    Ok(entries)
}

pub fn verify_expected_digests(
    policy_sha256: &str,
    lock_sha256: Option<&str>,
    expected_policy: Option<&str>,
    expected_lock: Option<&str>,
) -> Result<(), String> {
    if let Some(exp) = expected_policy
        && exp != policy_sha256
    {
        return Err(format!(
            "policy SHA-256 mismatch: expected {exp}, actual {policy_sha256}"
        ));
    }
    if let Some(exp) = expected_lock {
        match lock_sha256 {
            Some(actual) if actual == exp => {}
            Some(actual) => {
                return Err(format!(
                    "lock SHA-256 mismatch: expected {exp}, actual {actual}"
                ));
            }
            None => {
                return Err(
                    "expected --lock SHA-256 specified, but no schema.lock file was loaded".into(),
                );
            }
        }
    }
    Ok(())
}

pub fn collect_and_verify_file_pins(
    program: &Program,
    fs_host: Option<&HostFs>,
    manifest: Option<&BTreeMap<String, String>>,
) -> Result<BTreeMap<String, FileInputPin>, String> {
    let mut pins = BTreeMap::new();
    for step in sink_steps(program) {
        if let dana_core::ir::Op::Read(src_idx, _) = program.plans[step].1
            && let Adapter::File(rel, _) = &program.sources[src_idx].ty.0
        {
            if pins.contains_key(rel) {
                continue;
            }
            let host =
                fs_host.ok_or_else(|| "missing --root directory for file source".to_owned())?;
            let (file, _, identity) = host.open_read(rel)?;
            let (sha256, bytes) = sha256_reader(file)?;
            if let Some(m) = manifest {
                let Some(expected) = m.get(rel) else {
                    return Err(format!(
                        "input file '{rel}' is missing from --input-manifest"
                    ));
                };
                if expected != &sha256 {
                    return Err(format!(
                        "input manifest SHA-256 mismatch for '{rel}': expected {expected}, actual {sha256}"
                    ));
                }
            }
            pins.insert(
                rel.clone(),
                FileInputPin {
                    identity,
                    sha256,
                    bytes,
                },
            );
        }
    }
    Ok(pins)
}

pub fn verify_file_pin_unchanged(
    fs_host: &HostFs,
    rel: &str,
    pin: &FileInputPin,
) -> Result<(), String> {
    let (file, _, identity) = fs_host.open_read(rel)?;
    if identity != pin.identity {
        return Err(format!(
            "input file '{rel}' changed during execution (TOCTOU detected)"
        ));
    }
    let (sha256, bytes) = sha256_reader(file)?;
    if sha256 != pin.sha256 || bytes != pin.bytes {
        return Err(format!(
            "input file '{rel}' changed during execution (TOCTOU detected)"
        ));
    }
    Ok(())
}

pub fn hash_sqlite_db_files(db_path: &Path) -> Result<String, String> {
    let mut hasher = Sha256::new();
    let mut main_file = open_readonly_nofollow(db_path)?;
    hash_into(&mut hasher, &mut main_file)?;
    let mut wal_os = OsString::from(db_path.as_os_str());
    wal_os.push("-wal");
    let wal_path = PathBuf::from(wal_os);
    if let Ok(meta) = fs::symlink_metadata(&wal_path) {
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!("invalid SQLite WAL file '{}'", wal_path.display()));
        }
        hasher.update(b"DANA-SQLITE-WAL-V1");
        let mut wal_file = open_readonly_nofollow(&wal_path)?;
        hash_into(&mut hasher, &mut wal_file)?;
    }
    Ok(hex(&hasher.finalize()))
}

fn hash_into<R: Read>(hasher: &mut Sha256, reader: &mut R) -> Result<(), String> {
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = reader
            .read(&mut buf)
            .map_err(|e| format!("failed to read bytes for hashing: {e}"))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(())
}
