//! Proof-carrying export receipts (`dana run --attest` & `dana verify`) backed by OpenSSL 3 Ed25519.
//!
//! Receipts are canonical JSON payloads signed with Ed25519 and embedded in Parquet footer
//! `key_value_metadata` (`dana.attestation.v1`), HTML5 report clickable **"Verified by Dana"**
//! padlock drawers, and sidecar `<artifact>.dana-receipt.json` files.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::ffi::crypto::{Ed25519Keypair, ed25519_verify};
use crate::formats::crypto::{Sha256, sha256, to_hex_lower};
use crate::formats::json::{JsonValue, parse_json, to_json_compact};
use crate::formats::parquet::{
    embed_parquet_kv_metadata, parquet_attestable_digest, read_parquet_kv_metadata,
};
use crate::viz::xml_escape;

pub const PARQUET_ATTEST_KEY: &str = "dana.attestation.v1";
const HTML_RECEIPT_START: &str = "<!--DANA_ATTEST_START-->";
const HTML_RECEIPT_END: &str = "<!--DANA_ATTEST_END-->";
const HTML_SCRIPT_OPEN: &str = "<script type=\"application/json\" id=\"dana-attestation-receipt\">";
const HTML_SCRIPT_CLOSE: &str = "</script>";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttestationPayload {
    pub schema_version: String,
    pub artifact_path: String,
    pub artifact_sha256: String,
    pub source_sha256: Option<String>,
    pub vendor_lock_sha256: Option<String>,
    pub schema_lock_sha256: Option<String>,
    pub policy_sha256: Option<String>,
    pub formal_tier: String,
    pub min_group_size: Option<usize>,
    pub suppressed_rows: usize,
    pub inputs: Vec<(String, String)>,
    pub provenance_complete: Option<bool>,
    pub created_at_unix: u64,
    pub metric_name: Option<String>,
    pub metric_sha256: Option<String>,
    pub metric_value: Option<String>,
    pub input_rows: Option<usize>,
}

impl AttestationPayload {
    #[must_use]
    pub fn canonical_json(&self) -> String {
        let inputs_arr: Vec<JsonValue> = self
            .inputs
            .iter()
            .map(|(p, h)| {
                JsonValue::Object(vec![
                    ("path".to_string(), JsonValue::Str(p.clone())),
                    ("sha256".to_string(), JsonValue::Str(h.clone())),
                ])
            })
            .collect();
        let mut fields = vec![
            (
                "schema_version".to_string(),
                JsonValue::Str(self.schema_version.clone()),
            ),
            (
                "artifact_path".to_string(),
                JsonValue::Str(self.artifact_path.clone()),
            ),
            (
                "artifact_sha256".to_string(),
                JsonValue::Str(self.artifact_sha256.clone()),
            ),
            (
                "formal_tier".to_string(),
                JsonValue::Str(self.formal_tier.clone()),
            ),
            (
                "suppressed_rows".to_string(),
                JsonValue::Number(self.suppressed_rows.to_string()),
            ),
            ("inputs".to_string(), JsonValue::Array(inputs_arr)),
            (
                "created_at_unix".to_string(),
                JsonValue::Number(self.created_at_unix.to_string()),
            ),
        ];
        if let Some(ref s) = self.source_sha256 {
            fields.push(("source_sha256".to_string(), JsonValue::Str(s.clone())));
        }
        if let Some(ref s) = self.vendor_lock_sha256 {
            fields.push(("vendor_lock_sha256".to_string(), JsonValue::Str(s.clone())));
        }
        if let Some(ref s) = self.schema_lock_sha256 {
            fields.push(("schema_lock_sha256".to_string(), JsonValue::Str(s.clone())));
        }
        if let Some(ref s) = self.policy_sha256 {
            fields.push(("policy_sha256".to_string(), JsonValue::Str(s.clone())));
        }
        if let Some(k) = self.min_group_size {
            fields.push((
                "min_group_size".to_string(),
                JsonValue::Number(k.to_string()),
            ));
        }
        if let Some(complete) = self.provenance_complete {
            fields.push(("provenance_complete".to_string(), JsonValue::Bool(complete)));
        }
        for (name, value) in [
            ("metric_name", &self.metric_name),
            ("metric_sha256", &self.metric_sha256),
            ("metric_value", &self.metric_value),
        ] {
            if let Some(value) = value {
                fields.push((name.to_owned(), JsonValue::Str(value.clone())));
            }
        }
        if let Some(rows) = self.input_rows {
            fields.push(("input_rows".to_owned(), JsonValue::Number(rows.to_string())));
        }
        to_json_compact(&JsonValue::Object(fields))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedReceipt {
    pub payload: AttestationPayload,
    pub canonical_payload_json: String,
    pub public_key_hex: String,
    pub signature_hex: String,
}

#[derive(Clone, Debug)]
pub struct VerifyReport {
    pub artifact_path: String,
    pub source_kind: &'static str,
    pub public_key_hex: String,
    pub artifact_sha256: String,
    pub formal_tier: String,
    pub receipt: SignedReceipt,
}

#[must_use]
pub fn unix_timestamp_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

#[must_use]
pub fn sha256_file_hex(path: &Path) -> Option<String> {
    let mut reader = File::open(path).ok()?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 16 * 1024];
    loop {
        use io::Read;
        let n = reader.read(&mut buf).ok()?;
        if n == 0 {
            return Some(to_hex_lower(&hasher.finalize()));
        }
        hasher.update(&buf[..n]);
    }
}

#[must_use]
pub fn sidecar_path_for(artifact: &Path) -> PathBuf {
    let mut os = artifact.as_os_str().to_os_string();
    os.push(".dana-receipt.json");
    PathBuf::from(os)
}

/// Sign an [`AttestationPayload`] with an Ed25519 keypair.
///
/// # Errors
/// Returns an error string if OpenSSL Ed25519 signing fails.
pub fn sign_receipt(
    payload: AttestationPayload,
    keypair: &Ed25519Keypair,
) -> Result<SignedReceipt, String> {
    let canonical = payload.canonical_json();
    let sig = keypair.sign(canonical.as_bytes())?;
    Ok(SignedReceipt {
        payload,
        canonical_payload_json: canonical,
        public_key_hex: to_hex_lower(&keypair.public_key_bytes()),
        signature_hex: to_hex_lower(&sig),
    })
}

/// Serialize a [`SignedReceipt`] to a self-contained in-toto-compatible JSON envelope.
#[must_use]
pub fn receipt_to_json(receipt: &SignedReceipt) -> String {
    let env = JsonValue::Object(vec![
        (
            "payloadType".to_string(),
            JsonValue::Str("application/vnd.dana.attestation+json".to_string()),
        ),
        (
            "payload".to_string(),
            JsonValue::Str(receipt.canonical_payload_json.clone()),
        ),
        (
            "algorithm".to_string(),
            JsonValue::Str("ed25519".to_string()),
        ),
        (
            "public_key".to_string(),
            JsonValue::Str(receipt.public_key_hex.clone()),
        ),
        (
            "signature".to_string(),
            JsonValue::Str(receipt.signature_hex.clone()),
        ),
    ]);
    to_json_compact(&env)
}

/// Parse a [`SignedReceipt`] JSON envelope.
///
/// # Errors
/// Returns an error string on malformed JSON or missing required fields.
pub fn parse_receipt_json(raw: &str) -> Result<SignedReceipt, String> {
    let val = parse_json(raw).map_err(|e| format!("invalid receipt JSON: {e}"))?;
    let payload_str = val
        .get("payload")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "receipt missing `payload` string".to_string())?
        .to_string();
    let public_key_hex = val
        .get("public_key")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "receipt missing `public_key`".to_string())?
        .to_string();
    let signature_hex = val
        .get("signature")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "receipt missing `signature`".to_string())?
        .to_string();

    let pval = parse_json(&payload_str).map_err(|e| format!("invalid receipt payload: {e}"))?;
    let schema_version = pval
        .get("schema_version")
        .and_then(JsonValue::as_str)
        .unwrap_or("dana.attestation.v1")
        .to_string();
    let artifact_path = pval
        .get("artifact_path")
        .and_then(JsonValue::as_str)
        .unwrap_or("")
        .to_string();
    let artifact_sha256 = pval
        .get("artifact_sha256")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "receipt payload missing `artifact_sha256`".to_string())?
        .to_string();
    let formal_tier = pval
        .get("formal_tier")
        .and_then(JsonValue::as_str)
        .unwrap_or("core-v1.0-lean-verified")
        .to_string();
    let suppressed_rows = pval
        .get("suppressed_rows")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0);
    let created_at_unix = pval
        .get("created_at_unix")
        .and_then(JsonValue::as_i64)
        .and_then(|n| u64::try_from(n).ok())
        .unwrap_or(0);
    let min_group_size = pval
        .get("min_group_size")
        .and_then(JsonValue::as_i64)
        .and_then(|n| usize::try_from(n).ok());
    let mut inputs = Vec::new();
    if let Some(JsonValue::Array(arr)) = pval.get("inputs") {
        for item in arr {
            if let (Some(p), Some(h)) = (
                item.get("path").and_then(JsonValue::as_str),
                item.get("sha256").and_then(JsonValue::as_str),
            ) {
                inputs.push((p.to_string(), h.to_string()));
            }
        }
    }

    let metric_field = |key| pval.get(key).and_then(JsonValue::as_str).map(str::to_owned);
    Ok(SignedReceipt {
        payload: AttestationPayload {
            schema_version,
            artifact_path,
            artifact_sha256,
            source_sha256: pval
                .get("source_sha256")
                .and_then(JsonValue::as_str)
                .map(str::to_string),
            vendor_lock_sha256: pval
                .get("vendor_lock_sha256")
                .and_then(JsonValue::as_str)
                .map(str::to_string),
            schema_lock_sha256: pval
                .get("schema_lock_sha256")
                .and_then(JsonValue::as_str)
                .map(str::to_string),
            policy_sha256: pval
                .get("policy_sha256")
                .and_then(JsonValue::as_str)
                .map(str::to_string),
            formal_tier,
            min_group_size,
            suppressed_rows,
            inputs,
            provenance_complete: match pval.get("provenance_complete") {
                Some(JsonValue::Bool(complete)) => Some(*complete),
                _ => None,
            },
            created_at_unix,
            metric_name: metric_field("metric_name"),
            metric_sha256: metric_field("metric_sha256"),
            metric_value: metric_field("metric_value"),
            input_rows: pval
                .get("input_rows")
                .and_then(JsonValue::as_i64)
                .and_then(|rows| usize::try_from(rows).ok()),
        },
        canonical_payload_json: payload_str,
        public_key_hex,
        signature_hex,
    })
}

/// Verify the Ed25519 cryptographic signature on a [`SignedReceipt`], requiring `expected_pubkey_hex`
/// to pin the signer's public key.
///
/// # Errors
/// Returns an error string when no expected key is provided, on key mismatch, malformed hex, or invalid signature.
pub fn verify_receipt_signature(
    receipt: &SignedReceipt,
    expected_pubkey_hex: Option<&str>,
) -> Result<(), String> {
    let Some(expected) = expected_pubkey_hex else {
        return Err(
            "attestation verification requires a pinned public key (`--pubkey` or `trust pubkey` in `dana.policy`)"
                .to_string(),
        );
    };
    verify_receipt_signature_trusted(receipt, &[expected.to_string()])
}

/// Verify the Ed25519 cryptographic signature on a [`SignedReceipt`] against a non-empty list
/// of pinned hex-encoded Ed25519 public keys.
///
/// # Errors
/// Returns an error string when `trusted_pubkeys` is empty, no key matches, hex is malformed, or
/// signature verification fails.
fn verify_receipt_signature_trusted(
    receipt: &SignedReceipt,
    trusted_pubkeys: &[String],
) -> Result<(), String> {
    if trusted_pubkeys.is_empty() {
        return Err(
            "attestation verification requires a pinned public key (`--pubkey` or `trust pubkey` in `dana.policy`)"
                .to_string(),
        );
    }
    let pk_bytes = decode_hex_fixed::<32>(&receipt.public_key_hex)?;
    let sig_bytes = decode_hex_fixed::<64>(&receipt.signature_hex)?;
    let mut matched = false;
    for exp_hex in trusted_pubkeys {
        let exp_bytes = decode_hex_fixed::<32>(exp_hex)?;
        let mut diff = 0u8;
        for i in 0..32 {
            diff |= pk_bytes[i] ^ exp_bytes[i];
        }
        if diff == 0 {
            matched = true;
        }
    }
    if !matched {
        return Err(format!(
            "attestation public key `{}` is not trusted by pinned keys",
            receipt.public_key_hex
        ));
    }
    let ok = ed25519_verify(
        &pk_bytes,
        receipt.canonical_payload_json.as_bytes(),
        &sig_bytes,
    )?;
    if ok {
        Ok(())
    } else {
        Err("Ed25519 attestation signature verification failed".to_string())
    }
}

/// Embed a clickable **"Verified by Dana"** padlock drawer and receipt JSON inside an HTML5 report.
#[must_use]
pub fn embed_receipt_in_html(html: &str, receipt: &SignedReceipt) -> String {
    let stripped = strip_html_receipt(html);
    let receipt_json = receipt_to_json(receipt).replace('<', "\\u003c");
    let short_key = &receipt.public_key_hex[..receipt.public_key_hex.len().min(16)];
    let short_hash =
        &receipt.payload.artifact_sha256[..receipt.payload.artifact_sha256.len().min(16)];
    let drawer = format!(
        "{HTML_RECEIPT_START}\n\
         <details class=\"dana-attest-drawer\" style=\"margin-top:1.5rem;padding:0.75rem 1rem;border:1px solid #16a34a;border-radius:8px;background:#f0fdf4;color:#14532d;font-size:0.85rem\">\n\
         <summary style=\"cursor:pointer;font-weight:600\">Verified by Dana ({} | key:{short_key}… | sha256:{short_hash}…)</summary>\n\
         <pre style=\"margin-top:0.5rem;overflow-x:auto;font-size:0.75rem\">{}</pre>\n\
         {HTML_SCRIPT_OPEN}{receipt_json}{HTML_SCRIPT_CLOSE}\n\
         </details>\n\
         {HTML_RECEIPT_END}\n",
        xml_escape(&receipt.payload.formal_tier),
        xml_escape(&receipt.canonical_payload_json)
    );
    if let Some(pos) = stripped.rfind("</main>") {
        let mut out = String::with_capacity(stripped.len() + drawer.len());
        out.push_str(&stripped[..pos]);
        out.push_str(&drawer);
        out.push_str(&stripped[pos..]);
        out
    } else {
        format!("{stripped}{drawer}")
    }
}

/// Extract an embedded receipt from an HTML5 report, returning `(canonical_body, receipt_json)`.
#[must_use]
pub fn extract_receipt_from_html(html: &str) -> Option<(String, String)> {
    let start = html.find(HTML_RECEIPT_START)?;
    let end = html[start..].find(HTML_RECEIPT_END)? + start + HTML_RECEIPT_END.len();
    let block = &html[start..end];
    let s_open = block.find(HTML_SCRIPT_OPEN)? + HTML_SCRIPT_OPEN.len();
    let s_close = block[s_open..].find(HTML_SCRIPT_CLOSE)? + s_open;
    let raw_json = block[s_open..s_close].replace("<\\/", "</");
    let stripped = strip_html_receipt(html);
    Some((stripped, raw_json))
}

fn strip_html_receipt(html: &str) -> String {
    if let Some(start) = html.find(HTML_RECEIPT_START)
        && let Some(end_rel) = html[start..].find(HTML_RECEIPT_END)
    {
        let mut end = start + end_rel + HTML_RECEIPT_END.len();
        if html[end..].starts_with('\n') {
            end += 1;
        }
        let mut out = String::with_capacity(html.len());
        out.push_str(&html[..start]);
        out.push_str(&html[end..]);
        return out;
    }
    html.to_string()
}

static ATTEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn artifact_is_private(artifact: &Path) -> bool {
    #[cfg(unix)]
    {
        fs::metadata(artifact)
            .map(|m| (m.permissions().mode() & 0o077) == 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        let _ = artifact;
        false
    }
}

#[derive(Debug)]
pub(crate) struct StagedWrite {
    pub(crate) target: PathBuf,
    staged: PathBuf,
}

impl StagedWrite {
    pub(crate) fn new(
        target: &Path,
        private: bool,
        writer: impl FnOnce(&mut File) -> io::Result<()>,
    ) -> io::Result<Self> {
        #[cfg(not(unix))]
        if private {
            return Err(io::Error::other("private 0600 writes are unsupported"));
        }
        let parent = parent_dir(target).canonicalize()?;
        #[cfg(unix)]
        if private {
            let mode = fs::metadata(&parent)?.permissions().mode();
            if mode & 0o022 != 0 && mode & 0o1000 == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "private output directory is writable by other users",
                ));
            }
        }
        let name = target
            .file_name()
            .ok_or_else(|| io::Error::other("missing output name"))?;
        let target = parent.join(name);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = ATTEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = parent.join(format!(".dana-stage.{pid}.{seq}"));
            let mut dirs = fs::DirBuilder::new();
            #[cfg(unix)]
            dirs.mode(0o700);
            match dirs.create(&dir) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
            let entry = Self {
                target,
                staged: dir.join("data"),
            };
            let mut opts = OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            if private {
                opts.mode(0o600);
            }
            let mut file = opts.open(&entry.staged)?;
            #[cfg(unix)]
            if private {
                file.set_permissions(fs::Permissions::from_mode(0o600))?;
            }
            writer(&mut file)?;
            file.flush()?;
            file.sync_all()?;
            return Ok(entry);
        }
        Err(io::Error::other(
            "could not create output staging directory",
        ))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.staged
    }

    pub(crate) fn publish(&self) -> io::Result<()> {
        fs::rename(&self.staged, &self.target)
    }
}

impl Drop for StagedWrite {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.staged);
        if let Some(dir) = self.staged.parent() {
            let _ = fs::remove_dir(dir);
        }
    }
}

fn parent_dir(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn ensure_publishable(path: &Path) -> io::Result<()> {
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.is_file() => {
            Err(io::Error::other("output destination is not a regular file"))
        }
        Ok(_) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(err),
    }
}

pub(crate) struct PreparedAttestation {
    artifact: StagedWrite,
    sidecar: StagedWrite,
    receipt: SignedReceipt,
}

impl PreparedAttestation {
    pub(crate) fn publish(self) -> Result<SignedReceipt, String> {
        // Serialize cooperating publishers of a pair. A reader observing the
        // gap between renames still verifies the digest and fails closed.
        let publish = || -> io::Result<()> {
            let dir = File::open(parent_dir(&self.artifact.target))?;
            dir.lock()?;
            ensure_publishable(&self.artifact.target)?;
            ensure_publishable(&self.sidecar.target)?;
            let mut backup = self.sidecar.staged.clone();
            backup.set_file_name("previous-receipt");
            let had_receipt = match fs::hard_link(&self.sidecar.target, &backup) {
                Ok(()) => true,
                Err(err) if err.kind() == io::ErrorKind::NotFound => false,
                Err(err) => return Err(err),
            };
            if let Err(err) = self.sidecar.publish() {
                let _ = fs::remove_file(&backup);
                return Err(err);
            }
            if let Err(err) = self.artifact.publish() {
                if had_receipt {
                    fs::rename(&backup, &self.sidecar.target).map_err(|restore| {
                        io::Error::other(format!(
                            "{err}; could not restore the previous receipt at {}: {restore}",
                            backup.display()
                        ))
                    })?;
                } else {
                    let _ = fs::remove_file(&self.sidecar.target);
                }
                return Err(err);
            }
            if had_receipt {
                let _ = fs::remove_file(&backup);
            }
            Ok(())
        };
        publish().map_err(|err| format!("{}: {err}", self.artifact.target.display()))?;
        Ok(self.receipt)
    }
}

pub(crate) fn prepare_attestation(
    artifact: StagedWrite,
    mut payload: AttestationPayload,
    keypair: &Ed25519Keypair,
    private: bool,
) -> Result<PreparedAttestation, String> {
    let display_path = &payload.artifact_path;
    ensure_publishable(&artifact.target).map_err(|err| format!("{display_path}: {err}"))?;
    let lower = artifact.target.to_string_lossy().to_ascii_lowercase();
    let read_error = |err| format!("{display_path}: {err}");
    let (receipt, embedded) = if lower.ends_with(".parquet") {
        let bytes = fs::read(artifact.path()).map_err(read_error)?;
        payload.artifact_sha256 = parquet_attestable_digest(&bytes, PARQUET_ATTEST_KEY)?;
        let receipt = sign_receipt(payload, keypair)?;
        let data =
            embed_parquet_kv_metadata(&bytes, PARQUET_ATTEST_KEY, &receipt_to_json(&receipt))?;
        (receipt, Some(data))
    } else if lower.ends_with(".html") || lower.ends_with(".htm") {
        let html = fs::read_to_string(artifact.path()).map_err(read_error)?;
        let html = strip_html_receipt(&html);
        payload.artifact_sha256 = to_hex_lower(&sha256(html.as_bytes()));
        let receipt = sign_receipt(payload, keypair)?;
        let data = embed_receipt_in_html(&html, &receipt);
        (receipt, Some(data.into_bytes()))
    } else {
        payload.artifact_sha256 = sha256_file_hex(artifact.path())
            .ok_or_else(|| format!("{display_path}: could not digest staged artifact"))?;
        (sign_receipt(payload, keypair)?, None)
    };
    let staged = if let Some(data) = embedded {
        StagedWrite::new(&artifact.target, private, |file| file.write_all(&data))
            .map_err(|err| format!("{}: {err}", artifact.target.display()))?
    } else {
        #[cfg(unix)]
        if private {
            File::open(artifact.path())
                .and_then(|file| file.set_permissions(fs::Permissions::from_mode(0o600)))
                .map_err(|err| format!("{}: {err}", artifact.target.display()))?;
        }
        artifact
    };
    let sidecar = sidecar_path_for(&staged.target);
    ensure_publishable(&sidecar).map_err(|err| format!("{}: {err}", sidecar.display()))?;
    let sidecar = StagedWrite::new(&sidecar, private, |file| {
        writeln!(file, "{}", receipt_to_json(&receipt))
    })
    .map_err(|err| format!("{}: {err}", sidecar.display()))?;
    Ok(PreparedAttestation {
        artifact: staged,
        sidecar,
        receipt,
    })
}

/// Attest an artifact on disk: embeds the Ed25519 receipt in Parquet footer metadata or HTML5
/// padlock drawer (when applicable) and writes the sidecar `.dana-receipt.json`.
/// Artifact files that are already owner-only and their sidecars are published with mode `0600`.
///
/// # Errors
/// Returns an error string on I/O, Parquet/HTML formatting, or signing errors.
pub fn attest_artifact_file(
    artifact: &Path,
    mut payload: AttestationPayload,
    keypair: &Ed25519Keypair,
) -> Result<SignedReceipt, String> {
    let private = artifact_is_private(artifact);
    let mut source =
        File::open(artifact).map_err(|err| format!("{}: {err}", artifact.display()))?;
    let staged = StagedWrite::new(artifact, private, |file| {
        io::copy(&mut source, file)?;
        Ok(())
    })
    .map_err(|err| format!("{}: {err}", artifact.display()))?;
    payload.artifact_path = artifact.display().to_string();
    prepare_attestation(staged, payload, keypair, private)?.publish()
}

/// Verify an artifact's embedded Parquet/HTML receipt or sidecar `.dana-receipt.json`, requiring
/// `expected_pubkey_hex` to pin the signer key and verifying the SHA-256 content digest.
///
/// # Errors
/// Returns an error string if no key is provided, no receipt exists, the signature is invalid, the
/// public key does not match `expected_pubkey_hex`, or the artifact bytes have been tampered with.
pub fn verify_artifact(
    artifact: &Path,
    expected_pubkey_hex: Option<&str>,
) -> Result<VerifyReport, String> {
    let Some(expected) = expected_pubkey_hex else {
        return Err(
            "attestation verification requires a pinned public key (`--pubkey` or `trust pubkey` in `dana.policy`)"
                .to_string(),
        );
    };
    verify_artifact_trusted(artifact, &[expected.to_string()])
}

/// Verify an artifact's embedded Parquet/HTML receipt or sidecar `.dana-receipt.json` against a
/// non-empty list of pinned Ed25519 hex public keys.
///
/// # Errors
/// Returns an error string if `trusted_pubkeys` is empty, no receipt exists, the key is untrusted,
/// the signature is invalid, or the artifact bytes have been tampered with.
pub(crate) fn verify_artifact_trusted(
    artifact: &Path,
    trusted_pubkeys: &[String],
) -> Result<VerifyReport, String> {
    load_verified_artifact(artifact, trusted_pubkeys).map(|(report, _)| report)
}

pub(crate) fn load_verified_artifact(
    artifact: &Path,
    trusted_pubkeys: &[String],
) -> Result<(VerifyReport, Vec<u8>), String> {
    if trusted_pubkeys.is_empty() {
        return Err(
            "attestation verification requires a pinned public key (`--pubkey` or `trust pubkey` in `dana.policy`)"
                .to_string(),
        );
    }
    let raw_bytes = fs::read(artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
    let lower = artifact.to_string_lossy().to_ascii_lowercase();

    if lower.ends_with(".dana-receipt.json") {
        let text = std::str::from_utf8(&raw_bytes).map_err(|_| "receipt is not UTF-8")?;
        let receipt = parse_receipt_json(text)?;
        verify_receipt_signature_trusted(&receipt, trusted_pubkeys)?;
        let payload = &receipt.payload;
        if payload.schema_version != PARQUET_ATTEST_KEY
            || payload.metric_name.as_ref().is_none_or(String::is_empty)
            || payload
                .metric_sha256
                .as_deref()
                .is_none_or(|hash| decode_hex_fixed::<32>(hash).is_err())
        {
            return Err("standalone verification requires a metric receipt".to_owned());
        }
        let value = payload
            .metric_value
            .as_deref()
            .ok_or("metric receipt is missing its value")?;
        let actual_digest = to_hex_lower(&sha256(value.as_bytes()));
        if payload.artifact_sha256 != actual_digest {
            return Err("metric receipt value digest does not match".to_owned());
        }
        let report = VerifyReport {
            artifact_path: artifact.display().to_string(),
            source_kind: "metric-receipt",
            public_key_hex: receipt.public_key_hex.clone(),
            artifact_sha256: actual_digest,
            formal_tier: payload.formal_tier.clone(),
            receipt,
        };
        return Ok((report, raw_bytes));
    }

    let (source_kind, receipt_json, actual_digest) = if lower.ends_with(".parquet") {
        let kv = read_parquet_kv_metadata(&raw_bytes)?;
        let embedded = kv
            .into_iter()
            .find(|(k, _)| k == PARQUET_ATTEST_KEY)
            .and_then(|(_, v)| v);
        let digest = parquet_attestable_digest(&raw_bytes, PARQUET_ATTEST_KEY)?;
        if let Some(rj) = embedded {
            ("parquet-footer", rj, digest)
        } else {
            let sc = sidecar_path_for(artifact);
            let rj = fs::read_to_string(&sc).map_err(|_| {
                format!(
                    "no attestation found in Parquet footer or sidecar `{}`",
                    sc.display()
                )
            })?;
            ("sidecar", rj, digest)
        }
    } else if lower.ends_with(".html") || lower.ends_with(".htm") {
        let html = std::str::from_utf8(&raw_bytes)
            .map_err(|_| format!("{}: non-UTF-8 HTML artifact", artifact.display()))?;
        if let Some((canonical_html, rj)) = extract_receipt_from_html(html) {
            let digest = to_hex_lower(&sha256(canonical_html.as_bytes()));
            ("html-padlock", rj, digest)
        } else {
            let sc = sidecar_path_for(artifact);
            let rj = fs::read_to_string(&sc).map_err(|_| {
                format!(
                    "no attestation found in HTML padlock or sidecar `{}`",
                    sc.display()
                )
            })?;
            let digest = to_hex_lower(&sha256(&raw_bytes));
            ("sidecar", rj, digest)
        }
    } else {
        let sc = sidecar_path_for(artifact);
        let rj = fs::read_to_string(&sc)
            .map_err(|_| format!("no attestation sidecar found at `{}`", sc.display()))?;
        let digest = to_hex_lower(&sha256(&raw_bytes));
        ("sidecar", rj, digest)
    };

    let receipt = parse_receipt_json(&receipt_json)?;
    if receipt.payload.metric_name.is_some()
        || receipt.payload.metric_sha256.is_some()
        || receipt.payload.metric_value.is_some()
    {
        return Err("metric receipts cannot verify file artifacts".to_owned());
    }
    verify_receipt_signature_trusted(&receipt, trusted_pubkeys)?;
    if receipt.payload.artifact_sha256 != actual_digest {
        return Err(format!(
            "artifact content tamper detected for `{}`: receipt sha256 `{}`, actual `{}`",
            artifact.display(),
            receipt.payload.artifact_sha256,
            actual_digest
        ));
    }

    let report = VerifyReport {
        artifact_path: artifact.display().to_string(),
        source_kind,
        public_key_hex: receipt.public_key_hex.clone(),
        artifact_sha256: actual_digest,
        formal_tier: receipt.payload.formal_tier.clone(),
        receipt,
    };
    Ok((report, raw_bytes))
}

/// Load a 32-byte hex Ed25519 private seed from disk, or generate a fresh keypair when `None`.
///
/// # Errors
/// Returns an error string if the key file cannot be read or is not 64 hex characters.
pub fn load_or_generate_keypair(seed_path: Option<&Path>) -> Result<Ed25519Keypair, String> {
    match seed_path {
        Some(p) => {
            let raw = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
            let seed = decode_hex_fixed::<32>(raw.trim())?;
            Ed25519Keypair::from_seed(seed)
        }
        None => Ed25519Keypair::generate(),
    }
}

/// Decode a fixed-length hex string into `[u8; N]`.
///
/// # Errors
/// Returns an error string on length mismatch or non-hex characters.
pub fn decode_hex_fixed<const N: usize>(hex: &str) -> Result<[u8; N], String> {
    let trimmed = hex.trim();
    if trimmed.len() != N * 2 {
        return Err(format!(
            "expected {} hex chars ({N} bytes), got {}",
            N * 2,
            trimmed.len()
        ));
    }
    let mut out = [0u8; N];
    let bytes = trimmed.as_bytes();
    for i in 0..N {
        let hi = (bytes[i * 2] as char)
            .to_digit(16)
            .ok_or_else(|| "invalid hex character".to_string())?;
        let lo = (bytes[i * 2 + 1] as char)
            .to_digit(16)
            .ok_or_else(|| "invalid hex character".to_string())?;
        out[i] = ((hi << 4) | lo) as u8;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failed_artifact_publication_preserves_the_previous_receipt() -> Result<(), String> {
        let target = std::env::temp_dir().join("dana-attestation-test");
        let stage = StagedWrite::new(&target, false, |_| Ok(())).map_err(|e| e.to_string())?;
        let target = stage.path().with_file_name("out.csv");
        let sidecar = sidecar_path_for(&target);
        let run = || -> Result<(), String> {
            fs::write(&target, b"previous artifact").map_err(|e| e.to_string())?;
            let key = load_or_generate_keypair(None)?;
            let payload = AttestationPayload {
                schema_version: PARQUET_ATTEST_KEY.to_string(),
                artifact_path: "out.csv".to_string(),
                artifact_sha256: String::new(),
                source_sha256: None,
                vendor_lock_sha256: None,
                schema_lock_sha256: None,
                policy_sha256: None,
                formal_tier: "surface-checked".to_string(),
                min_group_size: None,
                suppressed_rows: 0,
                inputs: Vec::new(),
                provenance_complete: None,
                created_at_unix: 0,
                metric_name: None,
                metric_sha256: None,
                metric_value: None,
                input_rows: None,
            };
            let old = attest_artifact_file(&target, payload.clone(), &key)?;
            let new = StagedWrite::new(&target, false, |file| file.write_all(b"new artifact"))
                .map_err(|e| e.to_string())?;
            let prepared = prepare_attestation(new, payload, &key, false)?;
            fs::remove_file(prepared.artifact.path()).map_err(|e| e.to_string())?;
            let result = prepared.publish();
            if result.is_ok() {
                return Err("expected artifact publication to fail".to_string());
            }
            let key_hex = to_hex_lower(&key.public_key_bytes());
            assert_eq!(verify_artifact(&target, Some(&key_hex))?.receipt, old);
            Ok(())
        };
        let result = run();
        let _ = fs::remove_file(&target);
        let _ = fs::remove_file(&sidecar);
        result
    }
}
