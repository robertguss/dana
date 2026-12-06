#![expect(
    unsafe_code,
    reason = "isolated FFI bindings to allowlisted system OpenSSL libcrypto"
)]

use std::ffi::{c_int, c_void};

unsafe extern "C" {
    fn RAND_bytes(buf: *mut u8, num: c_int) -> c_int;
    fn OPENSSL_cleanse(ptr: *mut c_void, len: usize);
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
