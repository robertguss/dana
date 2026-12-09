#![expect(
    unsafe_code,
    reason = "isolated FFI bindings to allowlisted system OpenSSL libcrypto"
)]

use std::ffi::{c_int, c_void};
use std::fmt;

unsafe extern "C" {
    fn RAND_bytes(buf: *mut u8, num: c_int) -> c_int;
    fn OPENSSL_cleanse(ptr: *mut c_void, len: usize);
}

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
        cleanse(&mut self.0);
    }
}

pub fn os_random_bytes(out: &mut [u8]) -> Result<(), String> {
    let len = c_int::try_from(out.len()).map_err(|_| "random buffer too large".to_string())?;
    if len == 0 {
        return Ok(());
    }
    let rc = unsafe { RAND_bytes(out.as_mut_ptr(), len) };
    if rc == 1 {
        Ok(())
    } else {
        Err("OpenSSL RAND_bytes failed".to_string())
    }
}

pub fn cleanse(bytes: &mut [u8]) {
    if !bytes.is_empty() {
        unsafe { OPENSSL_cleanse(bytes.as_mut_ptr().cast(), bytes.len()) };
    }
}
