//! Proof-carrying export receipts (`dana run --attest` & `dana verify`) backed by OpenSSL 3 Ed25519.
//!
//! Receipts are canonical JSON payloads signed with Ed25519 and embedded in Parquet footer
//! `key_value_metadata` (`dana.attestation.v1`), HTML5 report clickable **"Verified by Dana"**
//! padlock drawers, and sidecar `<artifact>.dana-receipt.json` files.

use std::fs::{self, OpenOptions};
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::ffi::crypto::{Ed25519Keypair, ed25519_verify};
use crate::formats::crypto::{sha256, to_hex_lower};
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
    pub created_at_unix: u64,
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
    let bytes = fs::read(path).ok()?;
    Some(to_hex_lower(&sha256(&bytes)))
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
            created_at_unix,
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
pub fn verify_receipt_signature_trusted(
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
            break;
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
    let receipt_json = receipt_to_json(receipt).replace("</", "<\\/");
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

fn write_attested_bytes(path: &Path, data: &[u8], is_private: bool) -> Result<(), String> {
    if !is_private {
        return fs::write(path, data).map_err(|e| format!("{}: {e}", path.display()));
    }
    #[cfg(not(unix))]
    {
        let _ = (path, data);
        return Err(
            "private 0600 attestation writes are not enforced on this platform".to_string(),
        );
    }
    #[cfg(unix)]
    {
        let parent = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("artifact");
        let pid = std::process::id();
        let mut tmp_opt = None;
        let mut last_err = None;
        for _ in 0..16 {
            let seq = ATTEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let candidate = parent.join(format!(".{file_name}.dana-attest-tmp.{pid}.{seq}"));
            let mut opts = OpenOptions::new();
            opts.write(true).create_new(true).mode(0o600);
            match opts.open(&candidate) {
                Ok(f) => {
                    tmp_opt = Some((candidate, f));
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => last_err = Some(e),
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        }
        let Some((tmp_path, mut file)) = tmp_opt else {
            return Err(last_err.map_or_else(
                || format!("{}: failed to allocate temporary file", path.display()),
                |e| format!("{}: {e}", path.display()),
            ));
        };
        if let Err(e) = (|| -> std::io::Result<()> {
            file.write_all(data)?;
            file.flush()?;
            file.sync_all()?;
            Ok(())
        })() {
            drop(file);
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("{}: {e}", path.display()));
        }
        drop(file);
        if let Err(e) = fs::set_permissions(&tmp_path, fs::Permissions::from_mode(0o600)) {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("{}: {e}", path.display()));
        }
        if let Err(e) = fs::rename(&tmp_path, path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("{}: {e}", path.display()));
        }
        Ok(())
    }
}

/// Attest an artifact on disk: embeds the Ed25519 receipt in Parquet footer metadata or HTML5
/// padlock drawer (when applicable) AND writes the sidecar `.dana-receipt.json`.
///
/// # Errors
/// Returns an error string on I/O, Parquet/HTML formatting, or signing errors.
pub fn attest_artifact_file(
    artifact: &Path,
    payload: AttestationPayload,
    keypair: &Ed25519Keypair,
) -> Result<SignedReceipt, String> {
    attest_artifact_file_with_privacy(artifact, payload, keypair, false)
}

/// Like [`attest_artifact_file`], additionally enforcing atomic `0600` writes for both the
/// artifact and its `.dana-receipt.json` sidecar when `force_private` is `true` or the artifact
/// already restricts group/other permissions on Unix.
///
/// # Errors
/// Returns an error string on I/O, Parquet/HTML formatting, or signing errors.
pub fn attest_artifact_file_with_privacy(
    artifact: &Path,
    mut payload: AttestationPayload,
    keypair: &Ed25519Keypair,
    force_private: bool,
) -> Result<SignedReceipt, String> {
    let lower = artifact.to_string_lossy().to_ascii_lowercase();
    let is_private = force_private || artifact_is_private(artifact);
    let raw_bytes = fs::read(artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
    payload.artifact_path = artifact.display().to_string();

    if lower.ends_with(".parquet") {
        payload.artifact_sha256 = parquet_attestable_digest(&raw_bytes, PARQUET_ATTEST_KEY)?;
        let receipt = sign_receipt(payload, keypair)?;
        let rjson = receipt_to_json(&receipt);
        let embedded = embed_parquet_kv_metadata(&raw_bytes, PARQUET_ATTEST_KEY, &rjson)?;
        write_attested_bytes(artifact, &embedded, is_private)?;
        write_attested_bytes(
            &sidecar_path_for(artifact),
            format!("{rjson}\n").as_bytes(),
            is_private,
        )?;
        Ok(receipt)
    } else if lower.ends_with(".html") || lower.ends_with(".htm") {
        let html = String::from_utf8(raw_bytes)
            .map_err(|_| format!("{}: non-UTF-8 HTML artifact", artifact.display()))?;
        let canonical_html = strip_html_receipt(&html);
        payload.artifact_sha256 = to_hex_lower(&sha256(canonical_html.as_bytes()));
        let receipt = sign_receipt(payload, keypair)?;
        let embedded = embed_receipt_in_html(&canonical_html, &receipt);
        write_attested_bytes(artifact, embedded.as_bytes(), is_private)?;
        write_attested_bytes(
            &sidecar_path_for(artifact),
            format!("{}\n", receipt_to_json(&receipt)).as_bytes(),
            is_private,
        )?;
        Ok(receipt)
    } else {
        payload.artifact_sha256 = to_hex_lower(&sha256(&raw_bytes));
        let receipt = sign_receipt(payload, keypair)?;
        write_attested_bytes(
            &sidecar_path_for(artifact),
            format!("{}\n", receipt_to_json(&receipt)).as_bytes(),
            is_private,
        )?;
        Ok(receipt)
    }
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
pub fn verify_artifact_trusted(
    artifact: &Path,
    trusted_pubkeys: &[String],
) -> Result<VerifyReport, String> {
    if trusted_pubkeys.is_empty() {
        return Err(
            "attestation verification requires a pinned public key (`--pubkey` or `trust pubkey` in `dana.policy`)"
                .to_string(),
        );
    }
    let raw_bytes = fs::read(artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
    let lower = artifact.to_string_lossy().to_ascii_lowercase();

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
        let html = String::from_utf8(raw_bytes.clone())
            .map_err(|_| format!("{}: non-UTF-8 HTML artifact", artifact.display()))?;
        if let Some((canonical_html, rj)) = extract_receipt_from_html(&html) {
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
    verify_receipt_signature_trusted(&receipt, trusted_pubkeys)?;
    if receipt.payload.artifact_sha256 != actual_digest {
        return Err(format!(
            "artifact content tamper detected for `{}`: receipt sha256 `{}`, actual `{}`",
            artifact.display(),
            receipt.payload.artifact_sha256,
            actual_digest
        ));
    }

    Ok(VerifyReport {
        artifact_path: artifact.display().to_string(),
        source_kind,
        public_key_hex: receipt.public_key_hex.clone(),
        artifact_sha256: actual_digest,
        formal_tier: receipt.payload.formal_tier.clone(),
        receipt,
    })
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
