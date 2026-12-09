#![forbid(unsafe_code)]

use crate::db::PostgresUri;
use crate::db::postgres::wire::{
    PgWire, parse_cstr_list, parse_error_response_sanitized, parse_param_status, push_cstr,
};
use crate::ffi::{SecretBuf, cleanse, os_random_bytes};
use dana_core::host::sanitize_display;
use dana_core::ir::sha256::{hmac_sha256, sha256};

const MIN_SCRAM_ITERATIONS: u32 = 4096;
const MAX_SCRAM_ITERATIONS: u32 = 600_000;

pub fn complete_auth(wire: &mut PgWire, uri: &PostgresUri) -> Result<(), String> {
    let mut scram_client_nonce: Option<String> = None;
    let mut scram_client_first_bare: Option<String> = None;
    let mut scram_expected_server_sig: Option<SecretBuf> = None;
    let mut scram_started = false;
    let mut scram_verified = false;
    let mut cleartext_sent = false;
    let mut authenticated = false;

    loop {
        let (tag, body) = wire.read_message()?;
        match tag {
            b'R' => {
                if body.len() < 4 {
                    wire.usable = false;
                    return Err("truncated PostgreSQL Authentication frame".into());
                }
                let auth_code = i32::from_be_bytes([body[0], body[1], body[2], body[3]]);
                let rest = &body[4..];
                if authenticated
                    || (cleartext_sent && auth_code != 0)
                    || (scram_started && !matches!(auth_code, 0 | 11 | 12))
                {
                    wire.usable = false;
                    return Err(
                        "unexpected PostgreSQL authentication message after auth started".into(),
                    );
                }
                match auth_code {
                    0 => {
                        if scram_started && !scram_verified {
                            wire.usable = false;
                            return Err(
                                "PostgreSQL AuthenticationOk before SCRAM verification completed"
                                    .into(),
                            );
                        }
                        authenticated = true;
                    }
                    3 => {
                        if !wire.tls_verified_full && !wire.peer_is_loopback {
                            wire.usable = false;
                            return Err(
                                "refusing cleartext PostgreSQL password authentication without verify-full TLS on non-loopback peer"
                                    .into(),
                            );
                        }
                        cleartext_sent = true;
                        let pass = uri.password.as_ref().ok_or_else(|| {
                            "PostgreSQL server requested cleartext password but none was provided"
                                .to_owned()
                        })?;
                        let pass_str = std::str::from_utf8(pass.as_bytes())
                            .map_err(|_| "PostgreSQL password is not valid UTF-8".to_owned())?;
                        let mut payload = Vec::with_capacity(pass_str.len() + 1);
                        push_cstr(&mut payload, pass_str)?;
                        let res = wire.send_tagged(b'p', &payload);
                        cleanse(&mut payload);
                        res?;
                    }
                    10 => {
                        scram_started = true;
                        let mechs = parse_cstr_list(rest)?;
                        if !mechs.iter().any(|m| m == "SCRAM-SHA-256") {
                            let safe_mechs: Vec<String> =
                                mechs.iter().map(|m| sanitize_display(m)).collect();
                            wire.usable = false;
                            return Err(format!(
                                "PostgreSQL server offered unsupported SASL mechanisms: {}",
                                safe_mechs.join(", ")
                            ));
                        }
                        let nonce = generate_scram_nonce()?;
                        let client_first_bare = format!("n=,r={nonce}");
                        let client_first_msg = format!("n,,{client_first_bare}");

                        let mut payload = Vec::new();
                        push_cstr(&mut payload, "SCRAM-SHA-256")?;
                        let msg_len = i32::try_from(client_first_msg.len())
                            .map_err(|_| "SASL initial response too large".to_owned())?;
                        payload.extend_from_slice(&msg_len.to_be_bytes());
                        payload.extend_from_slice(client_first_msg.as_bytes());
                        wire.send_tagged(b'p', &payload)?;

                        scram_client_nonce = Some(nonce);
                        scram_client_first_bare = Some(client_first_bare);
                    }
                    11 => {
                        let server_first = std::str::from_utf8(rest)
                            .map_err(|_| "invalid UTF-8 in SASLContinue".to_owned())?;
                        let client_nonce = scram_client_nonce
                            .take()
                            .ok_or_else(|| "received SASLContinue out of order".to_owned())?;
                        let client_first_bare = scram_client_first_bare
                            .take()
                            .ok_or_else(|| "missing SCRAM client-first-bare state".to_owned())?;
                        let pass = uri.password.as_ref().ok_or_else(|| {
                            "PostgreSQL server requested SCRAM-SHA-256 password but none was provided"
                                .to_owned()
                        })?;

                        let (combined_nonce, salt, iterations) =
                            parse_scram_server_first(server_first, &client_nonce)?;

                        let mut salted_password =
                            scram_pbkdf2_hmac_sha256(pass.as_bytes(), &salt, iterations);
                        let mut client_key = hmac_sha256(&salted_password, b"Client Key");
                        let mut stored_key = sha256(&client_key);
                        let client_final_no_proof = format!("c=biws,r={combined_nonce}");
                        let auth_message =
                            format!("{client_first_bare},{server_first},{client_final_no_proof}");
                        let mut client_sig = hmac_sha256(&stored_key, auth_message.as_bytes());
                        let mut client_proof = [0u8; 32];
                        for i in 0..32 {
                            client_proof[i] = client_key[i] ^ client_sig[i];
                        }

                        let mut server_key = hmac_sha256(&salted_password, b"Server Key");
                        let mut expected_sig = hmac_sha256(&server_key, auth_message.as_bytes());
                        scram_expected_server_sig = Some(SecretBuf::new(expected_sig.to_vec()));
                        cleanse(&mut expected_sig);

                        let mut client_final =
                            format!("{client_final_no_proof},p={}", base64_encode(&client_proof))
                                .into_bytes();
                        cleanse(&mut salted_password);
                        cleanse(&mut client_key);
                        cleanse(&mut stored_key);
                        cleanse(&mut client_sig);
                        cleanse(&mut client_proof);
                        cleanse(&mut server_key);

                        let send_res = wire.send_tagged(b'p', &client_final);
                        cleanse(&mut client_final);
                        send_res?;
                    }
                    12 => {
                        let server_final = std::str::from_utf8(rest)
                            .map_err(|_| "invalid UTF-8 in SASLFinal".to_owned())?;
                        let expected_buf = scram_expected_server_sig
                            .take()
                            .ok_or_else(|| "received SASLFinal before SASLContinue".to_owned())?;
                        let mut expected = [0u8; 32];
                        expected.copy_from_slice(expected_buf.as_bytes());
                        let res = verify_scram_server_final(server_final, &expected);
                        cleanse(&mut expected);
                        res?;
                        scram_verified = true;
                    }
                    other => {
                        wire.usable = false;
                        return Err(format!(
                            "unsupported PostgreSQL authentication type {other}"
                        ));
                    }
                }
            }
            b'S' => {
                if let Some((k, v)) = parse_param_status(&body) {
                    wire.insert_server_param(k, v);
                }
            }
            b'K' if authenticated => wire.set_backend_key(body)?,
            b'N' => {}
            b'E' => {
                wire.usable = false;
                return Err(parse_error_response_sanitized(&body));
            }
            b'Z' => {
                if body.len() != 1 || !matches!(body[0], b'I' | b'T' | b'E') {
                    wire.usable = false;
                    return Err("malformed PostgreSQL ReadyForQuery".into());
                }
                return if authenticated {
                    Ok(())
                } else {
                    wire.usable = false;
                    Err("PostgreSQL ReadyForQuery before AuthenticationOk".into())
                };
            }
            other => {
                wire.usable = false;
                return Err(format!(
                    "unexpected PostgreSQL startup message tag '{}' ({other})",
                    other as char
                ));
            }
        }
    }
}

pub fn scram_pbkdf2_hmac_sha256(password: &[u8], salt: &[u8], iterations: u32) -> [u8; 32] {
    if iterations == 0 {
        return [0u8; 32];
    }
    let mut salt_block = Vec::with_capacity(salt.len() + 4);
    salt_block.extend_from_slice(salt);
    salt_block.extend_from_slice(&1u32.to_be_bytes());

    let mut u = hmac_sha256(password, &salt_block);
    let mut acc = u;
    for _ in 1..iterations {
        u = hmac_sha256(password, &u);
        for i in 0..32 {
            acc[i] ^= u[i];
        }
    }
    cleanse(&mut u);
    acc
}

fn generate_scram_nonce() -> Result<String, String> {
    let mut raw = [0u8; 18];
    os_random_bytes(&mut raw)?;
    Ok(base64_encode(&raw))
}

pub fn parse_scram_server_first(
    msg: &str,
    client_nonce: &str,
) -> Result<(String, Vec<u8>, u32), String> {
    let mut combined_nonce = None;
    let mut salt_b64 = None;
    let mut iter = None;

    for part in msg.split(',') {
        if part.starts_with("m=") {
            return Err("unsupported mandatory SCRAM extension in server-first-message".into());
        } else if let Some(r) = part.strip_prefix("r=") {
            if combined_nonce.is_some() {
                return Err("duplicate r= attribute in SCRAM server-first-message".into());
            }
            combined_nonce = Some(r.to_owned());
        } else if let Some(s) = part.strip_prefix("s=") {
            if salt_b64.is_some() {
                return Err("duplicate s= attribute in SCRAM server-first-message".into());
            }
            salt_b64 = Some(s);
        } else if let Some(i) = part.strip_prefix("i=") {
            if iter.is_some() {
                return Err("duplicate i= attribute in SCRAM server-first-message".into());
            }
            iter = Some(
                i.parse::<u32>()
                    .map_err(|_| "invalid SCRAM iteration count".to_owned())?,
            );
        }
    }

    let r =
        combined_nonce.ok_or_else(|| "SCRAM server-first-message missing r= nonce".to_owned())?;
    if !r.starts_with(client_nonce)
        || r.len() <= client_nonce.len()
        || !r.bytes().all(|b| (0x21..=0x7E).contains(&b) && b != b',')
    {
        return Err("SCRAM server nonce does not validly extend client nonce".into());
    }
    let s_b64 = salt_b64.ok_or_else(|| "SCRAM server-first-message missing s= salt".to_owned())?;
    let salt = base64_decode(s_b64)?;
    if salt.is_empty() {
        return Err("SCRAM server-first-message has empty salt".into());
    }
    let iterations =
        iter.ok_or_else(|| "SCRAM server-first-message missing i= iteration count".to_owned())?;
    if !(MIN_SCRAM_ITERATIONS..=MAX_SCRAM_ITERATIONS).contains(&iterations) {
        return Err(format!(
            "SCRAM iteration count {iterations} outside allowed range {MIN_SCRAM_ITERATIONS}..={MAX_SCRAM_ITERATIONS}"
        ));
    }
    Ok((r, salt, iterations))
}

pub fn verify_scram_server_final(msg: &str, expected: &[u8; 32]) -> Result<(), String> {
    let mut verifier_b64 = None;
    for part in msg.split(',') {
        if part.starts_with("m=") {
            return Err("unsupported mandatory SCRAM extension in server-final-message".into());
        }
        if let Some(e) = part.strip_prefix("e=") {
            return Err(format!(
                "SCRAM server rejected auth: {}",
                sanitize_display(e)
            ));
        }
        if let Some(v) = part.strip_prefix("v=") {
            if verifier_b64.is_some() {
                return Err("duplicate v= attribute in SCRAM server-final-message".into());
            }
            verifier_b64 = Some(v);
        }
    }
    let v_b64 =
        verifier_b64.ok_or_else(|| "SCRAM server-final-message missing v= verifier".to_owned())?;
    let actual = base64_decode(v_b64)?;
    if actual.len() != 32 {
        return Err("SCRAM server verifier has invalid length".into());
    }
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= actual[i] ^ expected[i];
    }
    if diff != 0 {
        return Err("SCRAM-SHA-256 server signature verification failed".into());
    }
    Ok(())
}

pub fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = if chunk.len() > 1 {
            u32::from(chunk[1])
        } else {
            0
        };
        let b2 = if chunk.len() > 2 {
            u32::from(chunk[2])
        } else {
            0
        };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize] as char);
        if chunk.len() > 1 {
            out.push(TABLE[((triple >> 6) & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TABLE[(triple & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

pub fn base64_decode(input: &str) -> Result<Vec<u8>, String> {
    let bytes = input.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return Err(format!("invalid base64 length {}", bytes.len()));
    }
    let chunks = bytes.as_chunks::<4>().0;
    let total_chunks = chunks.len();
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for (chunk_idx, chunk) in chunks.iter().enumerate() {
        let mut vals = [0u32; 4];
        let mut pad = 0usize;
        for (val, &b) in vals.iter_mut().zip(chunk) {
            if b == b'=' {
                pad += 1;
                *val = 0;
            } else {
                if pad > 0 {
                    return Err("invalid base64 padding".into());
                }
                *val = match b {
                    b'A'..=b'Z' => u32::from(b - b'A'),
                    b'a'..=b'z' => u32::from(b - b'a' + 26),
                    b'0'..=b'9' => u32::from(b - b'0' + 52),
                    b'+' => 62,
                    b'/' => 63,
                    _ => return Err(format!("invalid base64 byte 0x{b:02x}")),
                };
            }
        }
        if pad > 2 || (pad > 0 && chunk_idx + 1 != total_chunks) {
            return Err("invalid base64 padding position".into());
        }
        let triple = (vals[0] << 18) | (vals[1] << 12) | (vals[2] << 6) | vals[3];
        if (pad == 1 && (triple & 0xFF) != 0) || (pad == 2 && (triple & 0xFFFF) != 0) {
            return Err("non-canonical base64 padding bits".into());
        }
        out.push(((triple >> 16) & 0xFF) as u8);
        if pad < 2 {
            out.push(((triple >> 8) & 0xFF) as u8);
        }
        if pad < 1 {
            out.push((triple & 0xFF) as u8);
        }
    }
    Ok(out)
}
