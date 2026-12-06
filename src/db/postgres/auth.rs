#![forbid(unsafe_code)]

use crate::db::PostgresUri;
use crate::db::postgres::wire::{
    PgWire, parse_cstr_list, parse_error_response_sanitized, parse_param_status, push_cstr,
};
use crate::ffi::{cleanse, os_random_bytes};
use crate::ir::sha256::{hmac_sha256, sha256};
use std::net::IpAddr;

const MAX_SCRAM_ITERATIONS: u32 = 600_000;

fn is_loopback_host(host: &str) -> bool {
    if host.eq_ignore_ascii_case("localhost") {
        return true;
    }
    host.parse::<IpAddr>().is_ok_and(|ip| ip.is_loopback())
}

pub fn complete_auth(wire: &mut PgWire, uri: &PostgresUri) -> Result<(), String> {
    let mut scram_client_nonce: Option<String> = None;
    let mut scram_client_first_bare: Option<String> = None;
    let mut scram_expected_server_sig: Option<[u8; 32]> = None;
    let mut scram_started = false;
    let mut authenticated = false;

    loop {
        let (tag, body) = wire.read_message()?;
        match tag {
            b'R' => {
                if body.len() < 4 {
                    return Err("truncated PostgreSQL Authentication frame".into());
                }
                let auth_code = i32::from_be_bytes([body[0], body[1], body[2], body[3]]);
                let rest = &body[4..];
                if authenticated || (scram_started && !matches!(auth_code, 0 | 11 | 12)) {
                    return Err(
                        "unexpected PostgreSQL authentication message after auth started".into(),
                    );
                }
                match auth_code {
                    0 => {
                        if scram_client_nonce.is_some() || scram_expected_server_sig.is_some() {
                            return Err(
                                "PostgreSQL AuthenticationOk before SCRAM verification completed"
                                    .into(),
                            );
                        }
                        authenticated = true;
                    }
                    3 => {
                        if !wire.in_tls && !is_loopback_host(&uri.host) {
                            return Err(
                                "refusing cleartext PostgreSQL password authentication without TLS on non-loopback host"
                                    .into(),
                            );
                        }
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
                            return Err(format!(
                                "PostgreSQL server offered unsupported SASL mechanisms: {mechs:?}"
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
                        let expected_sig = hmac_sha256(&server_key, auth_message.as_bytes());
                        scram_expected_server_sig = Some(expected_sig);

                        let client_final =
                            format!("{client_final_no_proof},p={}", base64_encode(&client_proof));
                        cleanse(&mut salted_password);
                        cleanse(&mut client_key);
                        cleanse(&mut stored_key);
                        cleanse(&mut client_sig);
                        cleanse(&mut client_proof);
                        cleanse(&mut server_key);

                        wire.send_tagged(b'p', client_final.as_bytes())?;
                    }
                    12 => {
                        let server_final = std::str::from_utf8(rest)
                            .map_err(|_| "invalid UTF-8 in SASLFinal".to_owned())?;
                        let mut expected = scram_expected_server_sig
                            .take()
                            .ok_or_else(|| "received SASLFinal before SASLContinue".to_owned())?;
                        let res = verify_scram_server_final(server_final, &expected);
                        cleanse(&mut expected);
                        res?;
                    }
                    other => {
                        return Err(format!(
                            "unsupported PostgreSQL authentication type {other}"
                        ));
                    }
                }
            }
            b'S' => {
                if let Some((k, v)) = parse_param_status(&body) {
                    wire.server_params.insert(k, v);
                }
            }
            b'K' | b'N' => {}
            b'E' => {
                return Err(parse_error_response_sanitized(&body));
            }
            b'Z' => {
                return if authenticated {
                    Ok(())
                } else {
                    Err("PostgreSQL ReadyForQuery before AuthenticationOk".into())
                };
            }
            other => {
                return Err(format!(
                    "unexpected PostgreSQL startup message tag '{}' ({other})",
                    other as char
                ));
            }
        }
    }
}

pub fn scram_pbkdf2_hmac_sha256(password: &[u8], salt: &[u8], iterations: u32) -> [u8; 32] {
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
        if let Some(r) = part.strip_prefix("r=") {
            combined_nonce = Some(r.to_owned());
        } else if let Some(s) = part.strip_prefix("s=") {
            salt_b64 = Some(s);
        } else if let Some(i) = part.strip_prefix("i=") {
            iter = Some(
                i.parse::<u32>()
                    .map_err(|_| format!("invalid SCRAM iteration count '{i}'"))?,
            );
        }
    }

    let r =
        combined_nonce.ok_or_else(|| "SCRAM server-first-message missing r= nonce".to_owned())?;
    if !r.starts_with(client_nonce) || r.len() <= client_nonce.len() {
        return Err("SCRAM server nonce does not extend client nonce".into());
    }
    let s_b64 = salt_b64.ok_or_else(|| "SCRAM server-first-message missing s= salt".to_owned())?;
    let salt = base64_decode(s_b64)?;
    let iterations =
        iter.ok_or_else(|| "SCRAM server-first-message missing i= iteration count".to_owned())?;
    if iterations == 0 || iterations > MAX_SCRAM_ITERATIONS {
        return Err(format!(
            "SCRAM iteration count {iterations} outside allowed range 1..={MAX_SCRAM_ITERATIONS}"
        ));
    }
    Ok((r, salt, iterations))
}

pub fn verify_scram_server_final(msg: &str, expected: &[u8; 32]) -> Result<(), String> {
    let mut verifier_b64 = None;
    for part in msg.split(',') {
        if let Some(e) = part.strip_prefix("e=") {
            return Err(format!("SCRAM server rejected auth: {e}"));
        }
        if let Some(v) = part.strip_prefix("v=") {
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
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for chunk in bytes.as_chunks::<4>().0 {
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
        if pad > 2 {
            return Err("excessive base64 padding".into());
        }
        let triple = (vals[0] << 18) | (vals[1] << 12) | (vals[2] << 6) | vals[3];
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
