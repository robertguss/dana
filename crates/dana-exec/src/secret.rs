#![forbid(unsafe_code)]

use std::fmt;
use zeroize::Zeroize;

pub struct SecretBuf(Vec<u8>);

impl SecretBuf {
    #[must_use]
    pub fn new(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl AsRef<[u8]> for SecretBuf {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl fmt::Debug for SecretBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SecretBuf([REDACTED])")
    }
}

impl Drop for SecretBuf {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

pub fn os_random_bytes(out: &mut [u8]) -> Result<(), String> {
    if out.is_empty() {
        return Ok(());
    }
    getrandom::fill(out).map_err(|e| format!("os_random_bytes failed: {e}"))
}

pub fn cleanse(bytes: &mut [u8]) {
    bytes.zeroize();
}
