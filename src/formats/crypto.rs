//! Pure-Rust FIPS 180-4 SHA-256 and RFC 2104 HMAC-SHA256 for keyed `pseudonymize`.
//!
//! Zero external crates, compiled under `#[forbid(unsafe_code)]` (enforced in `src/lib.rs`),
//! verified against FIPS 180-4 and RFC 4231 test vectors.

use std::fmt::Write as _;

use crate::oracle::value::{Val, render_public_val};

/// Minimum effective HMAC key material accepted for real-capability `pseudonymize`.
pub const MIN_PSEUDONYM_KEY_BYTES: usize = 16;

const K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

const H0: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// Incremental FIPS 180-4 SHA-256 hasher.
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bits: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: H0,
            buf: [0u8; 64],
            buf_len: 0,
            total_bits: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_bits = self.total_bits.wrapping_add((data.len() as u64) << 3);

        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            let take = need.min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                compress_block(&mut self.state, &block);
                self.buf_len = 0;
            }
        }

        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            compress_block(&mut self.state, &block);
            data = &data[64..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    #[must_use]
    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bits;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            compress_block(&mut self.state, &block);
            self.buf = [0u8; 64];
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        compress_block(&mut self.state, &block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

fn compress_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            block[i * 4],
            block[i * 4 + 1],
            block[i * 4 + 2],
            block[i * 4 + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// Compute one-shot SHA-256 digest.
#[must_use]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

/// Compute RFC 2104 HMAC-SHA256 digest.
#[must_use]
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut key_block = [0u8; 64];
    if key.len() > 64 {
        let mut hashed = sha256(key);
        key_block[..32].copy_from_slice(&hashed);
        zeroize_bytes(&mut hashed);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }

    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }

    let mut inner = Sha256::new();
    inner.update(&ipad);
    inner.update(data);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_hash);
    let out = outer.finalize();
    zeroize_bytes(&mut key_block);
    zeroize_bytes(&mut ipad);
    zeroize_bytes(&mut opad);
    out
}

/// Best-effort zeroization of sensitive byte buffers without `unsafe` or external crates.
pub fn zeroize_bytes(buf: &mut [u8]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

/// Best-effort zeroization of a sensitive string, leaving it empty.
pub fn zeroize_string(s: &mut String) {
    let mut bytes = std::mem::take(s).into_bytes();
    zeroize_bytes(&mut bytes);
}

/// Split an optional `v<digits>:` key-version prefix from raw secret key material.
#[must_use]
pub fn split_secret_key_version(key: &[u8]) -> (Option<&str>, &[u8]) {
    if key.len() < 3 || key[0] != b'v' {
        return (None, key);
    }
    let mut pos = 1usize;
    while pos < key.len() && key[pos].is_ascii_digit() {
        pos += 1;
    }
    if pos == 1 || pos >= key.len() || key[pos] != b':' {
        return (None, key);
    }
    let Ok(ver) = std::str::from_utf8(&key[..pos]) else {
        return (None, key);
    };
    (Some(ver), &key[pos + 1..])
}

/// Format bytes as lowercase hexadecimal.
#[must_use]
pub fn to_hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Compute a keyed HMAC-SHA256 pseudonym token (`"ps_<32-hex>"`, 128-bit MAC) for a Dana value.
///
/// Transparently unwraps `Option::Some` so nullable and non-nullable join keys produce identical
/// tokens, and encodes raw `Bytes` directly (avoiding length-only collisions).
#[must_use]
pub fn hmac_sha256_pseudonym(key: &[u8], val: &Val) -> String {
    hmac_sha256_pseudonym_versioned(key, val, None)
}

/// Compute a keyed HMAC-SHA256 pseudonym token, optionally using an explicit key version.
///
/// A `v<digits>:` prefix in `key` selects that version and is stripped from the raw key material.
/// Unversioned keys preserve the original `"dana.pseudonym.v1"` domain and `"ps_<32-hex>"` format.
#[must_use]
pub fn hmac_sha256_pseudonym_versioned(
    key: &[u8],
    val: &Val,
    explicit_version: Option<&str>,
) -> String {
    let mut cur = val;
    while let Val::OptSome(inner) = cur {
        cur = inner.as_ref();
    }
    match cur {
        Val::OptNone => hmac_pseudonym_cell(key, "", b"none", explicit_version),
        Val::Text(s) => hmac_pseudonym_cell(key, "text:", s.as_bytes(), explicit_version),
        Val::Bytes(bs) => hmac_pseudonym_cell(key, "bytes:", bs, explicit_version),
        other => hmac_pseudonym_cell(
            key,
            "val:",
            render_public_val(other).as_bytes(),
            explicit_version,
        ),
    }
}

pub(crate) fn hmac_pseudonym_cell(
    key: &[u8],
    prefix: &str,
    value: &[u8],
    explicit_version: Option<&str>,
) -> String {
    let (parsed_prefix_ver, stripped_key) = split_secret_key_version(key);
    let effective_version = explicit_version.or(parsed_prefix_ver);
    let effective_key = if parsed_prefix_ver.is_some() {
        stripped_key
    } else {
        key
    };
    let mut payload = Vec::new();
    if let Some(ver) = effective_version {
        payload.extend_from_slice(format!("dana.pseudonym.{ver}\0").as_bytes());
    } else {
        payload.extend_from_slice(b"dana.pseudonym.v1\0");
    }
    payload.extend_from_slice(prefix.as_bytes());
    payload.extend_from_slice(value);
    let mac = hmac_sha256(effective_key, &payload);
    if let Some(ver) = effective_version {
        format!("ps_{ver}_{}", to_hex_lower(&mac[..16]))
    } else {
        format!("ps_{}", to_hex_lower(&mac[..16]))
    }
}
