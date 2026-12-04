//! Safe RAII OpenSSL 3 `libcrypto` Ed25519 keygen/sign/verify and `RAND_bytes` CSPRNG shim.

#![expect(
    unsafe_code,
    reason = "isolated FFI bindings to allowlisted system OpenSSL libcrypto"
)]

use std::ffi::{c_int, c_void};
use std::ptr;

const EVP_PKEY_ED25519: c_int = 1087;

#[repr(C)]
struct EvpPkey {
    _opaque: [u8; 0],
}

#[repr(C)]
struct EvpMdCtx {
    _opaque: [u8; 0],
}

unsafe extern "C" {
    fn RAND_bytes(buf: *mut u8, num: c_int) -> c_int;
    fn EVP_PKEY_new_raw_private_key(
        ty: c_int,
        e: *mut c_void,
        priv_key: *const u8,
        len: usize,
    ) -> *mut EvpPkey;
    fn EVP_PKEY_new_raw_public_key(
        ty: c_int,
        e: *mut c_void,
        pub_key: *const u8,
        len: usize,
    ) -> *mut EvpPkey;
    fn EVP_PKEY_get_raw_public_key(
        pkey: *const EvpPkey,
        pub_buf: *mut u8,
        len: *mut usize,
    ) -> c_int;
    fn EVP_PKEY_free(pkey: *mut EvpPkey);
    fn EVP_MD_CTX_new() -> *mut EvpMdCtx;
    fn EVP_MD_CTX_free(ctx: *mut EvpMdCtx);
    fn EVP_DigestSignInit(
        ctx: *mut EvpMdCtx,
        pctx: *mut *mut c_void,
        md: *const c_void,
        e: *mut c_void,
        pkey: *mut EvpPkey,
    ) -> c_int;
    fn EVP_DigestSign(
        ctx: *mut EvpMdCtx,
        sigret: *mut u8,
        siglen: *mut usize,
        tbs: *const u8,
        tbslen: usize,
    ) -> c_int;
    fn EVP_DigestVerifyInit(
        ctx: *mut EvpMdCtx,
        pctx: *mut *mut c_void,
        md: *const c_void,
        e: *mut c_void,
        pkey: *mut EvpPkey,
    ) -> c_int;
    fn EVP_DigestVerify(
        ctx: *mut EvpMdCtx,
        sigret: *const u8,
        siglen: usize,
        tbs: *const u8,
        tbslen: usize,
    ) -> c_int;
}

struct OwnedPkey(*mut EvpPkey);

impl Drop for OwnedPkey {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: `self.0` was allocated by OpenSSL `EVP_PKEY_new_raw_*` and is owned uniquely.
            unsafe { EVP_PKEY_free(self.0) };
        }
    }
}

struct OwnedMdCtx(*mut EvpMdCtx);

impl Drop for OwnedMdCtx {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: `self.0` was allocated by `EVP_MD_CTX_new` and is owned uniquely.
            unsafe { EVP_MD_CTX_free(self.0) };
        }
    }
}

/// Fill `out` with cryptographically secure random bytes from OpenSSL `RAND_bytes`.
///
/// # Errors
/// Returns an error string if the CSPRNG fails or `out.len()` exceeds `c_int::MAX`.
pub fn os_random_bytes(out: &mut [u8]) -> Result<(), String> {
    let len = c_int::try_from(out.len()).map_err(|_| "random buffer too large".to_string())?;
    if len == 0 {
        return Ok(());
    }
    // SAFETY: `out` is a valid writable slice of `len` bytes.
    let rc = unsafe { RAND_bytes(out.as_mut_ptr(), len) };
    if rc == 1 {
        Ok(())
    } else {
        Err("OpenSSL RAND_bytes failed".to_string())
    }
}

/// Ed25519 signing keypair backed by OpenSSL 3 `EVP_PKEY` (secret seed zeroized on drop).
#[derive(Clone)]
pub struct Ed25519Keypair {
    secret: [u8; 32],
    public: [u8; 32],
}

impl std::fmt::Debug for Ed25519Keypair {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ed25519Keypair")
            .field("public_len", &self.public.len())
            .field("secret", &"[REDACTED]")
            .finish()
    }
}

impl Drop for Ed25519Keypair {
    fn drop(&mut self) {
        for slot in &mut self.secret {
            // SAFETY: writing zero to our own stack-owned byte before drop.
            unsafe { ptr::write_volatile(slot, 0) };
        }
    }
}

impl Ed25519Keypair {
    /// Generate a fresh random Ed25519 keypair using OpenSSL `RAND_bytes`.
    ///
    /// # Errors
    /// Returns an error string if OS randomness or OpenSSL key derivation fails.
    pub fn generate() -> Result<Self, String> {
        let mut seed = [0u8; 32];
        os_random_bytes(&mut seed)?;
        Self::from_seed(seed)
    }

    /// Construct an Ed25519 keypair deterministically from a 32-byte raw private seed.
    ///
    /// # Errors
    /// Returns an error string if OpenSSL key derivation fails.
    pub fn from_seed(seed: [u8; 32]) -> Result<Self, String> {
        // SAFETY: `seed` is a valid 32-byte Ed25519 private key buffer.
        let pkey_ptr = unsafe {
            EVP_PKEY_new_raw_private_key(
                EVP_PKEY_ED25519,
                ptr::null_mut(),
                seed.as_ptr(),
                seed.len(),
            )
        };
        if pkey_ptr.is_null() {
            return Err("OpenSSL EVP_PKEY_new_raw_private_key failed".to_string());
        }
        let pkey = OwnedPkey(pkey_ptr);
        let mut pub_bytes = [0u8; 32];
        let mut pub_len = pub_bytes.len();
        // SAFETY: `pkey.0` is a valid Ed25519 `EVP_PKEY` and `pub_bytes` holds 32 bytes.
        let rc =
            unsafe { EVP_PKEY_get_raw_public_key(pkey.0, pub_bytes.as_mut_ptr(), &mut pub_len) };
        if rc != 1 || pub_len != 32 {
            return Err("OpenSSL EVP_PKEY_get_raw_public_key failed".to_string());
        }
        Ok(Self {
            secret: seed,
            public: pub_bytes,
        })
    }

    #[must_use]
    pub const fn public_key_bytes(&self) -> [u8; 32] {
        self.public
    }

    #[must_use]
    pub const fn secret_seed_bytes(&self) -> [u8; 32] {
        self.secret
    }

    /// Produce a 64-byte Ed25519 signature over `message`.
    ///
    /// # Errors
    /// Returns an error string if OpenSSL signing fails.
    pub fn sign(&self, message: &[u8]) -> Result<[u8; 64], String> {
        // SAFETY: `self.secret` is a valid 32-byte Ed25519 private key.
        let pkey_ptr = unsafe {
            EVP_PKEY_new_raw_private_key(
                EVP_PKEY_ED25519,
                ptr::null_mut(),
                self.secret.as_ptr(),
                self.secret.len(),
            )
        };
        if pkey_ptr.is_null() {
            return Err("OpenSSL Ed25519 key load failed".to_string());
        }
        let pkey = OwnedPkey(pkey_ptr);
        // SAFETY: allocates a fresh OpenSSL digest context.
        let ctx_ptr = unsafe { EVP_MD_CTX_new() };
        if ctx_ptr.is_null() {
            return Err("OpenSSL EVP_MD_CTX_new failed".to_string());
        }
        let ctx = OwnedMdCtx(ctx_ptr);
        // SAFETY: Ed25519 requires NULL digest (`md = NULL`) per OpenSSL 3 docs.
        let init_rc = unsafe {
            EVP_DigestSignInit(ctx.0, ptr::null_mut(), ptr::null(), ptr::null_mut(), pkey.0)
        };
        if init_rc != 1 {
            return Err("OpenSSL EVP_DigestSignInit failed".to_string());
        }
        let mut sig = [0u8; 64];
        let mut sig_len = sig.len();
        // SAFETY: `sig` has 64 writable bytes and `message` is a valid slice.
        let sign_rc = unsafe {
            EVP_DigestSign(
                ctx.0,
                sig.as_mut_ptr(),
                &mut sig_len,
                message.as_ptr(),
                message.len(),
            )
        };
        if sign_rc != 1 || sig_len != 64 {
            return Err("OpenSSL EVP_DigestSign failed".to_string());
        }
        Ok(sig)
    }
}

/// Verify a 64-byte Ed25519 signature over `message` with a 32-byte raw public key.
///
/// # Errors
/// Returns an error string if OpenSSL fails to initialize verification; returns `Ok(false)` on
/// invalid signature.
pub fn ed25519_verify(
    public_key: &[u8; 32],
    message: &[u8],
    signature: &[u8; 64],
) -> Result<bool, String> {
    // SAFETY: `public_key` is a valid 32-byte Ed25519 public key.
    let pkey_ptr = unsafe {
        EVP_PKEY_new_raw_public_key(
            EVP_PKEY_ED25519,
            ptr::null_mut(),
            public_key.as_ptr(),
            public_key.len(),
        )
    };
    if pkey_ptr.is_null() {
        return Err("OpenSSL EVP_PKEY_new_raw_public_key failed".to_string());
    }
    let pkey = OwnedPkey(pkey_ptr);
    // SAFETY: allocates a fresh OpenSSL digest context.
    let ctx_ptr = unsafe { EVP_MD_CTX_new() };
    if ctx_ptr.is_null() {
        return Err("OpenSSL EVP_MD_CTX_new failed".to_string());
    }
    let ctx = OwnedMdCtx(ctx_ptr);
    // SAFETY: Ed25519 requires NULL digest (`md = NULL`).
    let init_rc = unsafe {
        EVP_DigestVerifyInit(ctx.0, ptr::null_mut(), ptr::null(), ptr::null_mut(), pkey.0)
    };
    if init_rc != 1 {
        return Err("OpenSSL EVP_DigestVerifyInit failed".to_string());
    }
    // SAFETY: `signature` (64 bytes) and `message` are valid readable slices.
    let rc = unsafe {
        EVP_DigestVerify(
            ctx.0,
            signature.as_ptr(),
            signature.len(),
            message.as_ptr(),
            message.len(),
        )
    };
    Ok(rc == 1)
}

#[repr(C)]
struct EvpCipherCtx {
    _opaque: [u8; 0],
}

#[repr(C)]
struct EvpCipher {
    _opaque: [u8; 0],
}

unsafe extern "C" {
    fn EVP_CIPHER_CTX_new() -> *mut EvpCipherCtx;
    fn EVP_CIPHER_CTX_free(ctx: *mut EvpCipherCtx);
    fn EVP_aes_256_ctr() -> *const EvpCipher;
    fn EVP_EncryptInit_ex(
        ctx: *mut EvpCipherCtx,
        cipher: *const EvpCipher,
        engine: *mut c_void,
        key: *const u8,
        iv: *const u8,
    ) -> c_int;
    fn EVP_EncryptUpdate(
        ctx: *mut EvpCipherCtx,
        out: *mut u8,
        out_len: *mut c_int,
        input: *const u8,
        len: c_int,
    ) -> c_int;
    fn OPENSSL_cleanse(ptr: *mut c_void, len: usize);
}

struct CipherContext(*mut EvpCipherCtx);

impl Drop for CipherContext {
    #[expect(
        clippy::undocumented_unsafe_blocks,
        reason = "unique OpenSSL context from EVP_CIPHER_CTX_new"
    )]
    fn drop(&mut self) {
        unsafe { EVP_CIPHER_CTX_free(self.0) };
    }
}

#[expect(
    clippy::undocumented_unsafe_blocks,
    reason = "checked EVP lengths and fixed AES-256 key and IV widths"
)]
pub(crate) fn aes_256_ctr(key: &[u8; 32], iv: &[u8; 16], data: &mut [u8]) -> std::io::Result<()> {
    let failure = || std::io::Error::other("OpenSSL AES-256-CTR failed");
    let ctx = CipherContext(unsafe { EVP_CIPHER_CTX_new() });
    if ctx.0.is_null()
        || unsafe {
            EVP_EncryptInit_ex(
                ctx.0,
                EVP_aes_256_ctr(),
                ptr::null_mut(),
                key.as_ptr(),
                iv.as_ptr(),
            )
        } != 1
    {
        return Err(failure());
    }
    for chunk in data.chunks_mut(1 << 20) {
        let len = chunk.len() as c_int;
        let mut written = 0;
        let bytes = chunk.as_mut_ptr();
        if unsafe { EVP_EncryptUpdate(ctx.0, bytes, &mut written, bytes, len) } != 1
            || written != len
        {
            return Err(failure());
        }
    }
    Ok(())
}

#[expect(
    clippy::undocumented_unsafe_blocks,
    reason = "OpenSSL cleanses the writable byte slice for its exact length"
)]
pub(crate) fn cleanse(bytes: &mut [u8]) {
    unsafe { OPENSSL_cleanse(bytes.as_mut_ptr().cast(), bytes.len()) };
}
