#![expect(
    unsafe_code,
    reason = "isolated FFI bindings to allowlisted system OpenSSL libssl and libcrypto"
)]

use std::ffi::{CStr, CString, c_char, c_int, c_long, c_uint, c_ulong, c_void};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{IpAddr, TcpStream};
use std::os::fd::AsRawFd;
use std::ptr;
use std::time::Duration;

const SSL_VERIFY_NONE: c_int = 0x00;
const SSL_VERIFY_PEER: c_int = 0x01;
const SSL_FILETYPE_PEM: c_int = 1;
const SSL_CTRL_MODE: c_int = 33;
const SSL_CTRL_SET_TLSEXT_HOSTNAME: c_int = 55;
const SSL_CTRL_SET_MIN_PROTO_VERSION: c_int = 123;
const SSL_CTRL_GET_MIN_PROTO_VERSION: c_int = 130;
const SSL_MODE_AUTO_RETRY: c_long = 0x0000_0004;
const TLSEXT_NAMETYPE_HOST_NAME: c_long = 0;
const TLS1_2_VERSION: c_long = 0x0303;
const X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS: c_uint = 0x04;
const X509_V_OK: c_long = 0;

const SSL_ERROR_WANT_READ: c_int = 2;
const SSL_ERROR_WANT_WRITE: c_int = 3;
const SSL_ERROR_SYSCALL: c_int = 5;
const SSL_ERROR_ZERO_RETURN: c_int = 6;

#[repr(C)]
struct SslMethod {
    _opaque: [u8; 0],
}

#[repr(C)]
struct SslCtx {
    _opaque: [u8; 0],
}

#[repr(C)]
struct Ssl {
    _opaque: [u8; 0],
}

#[repr(C)]
struct X509VerifyParam {
    _opaque: [u8; 0],
}

unsafe extern "C" {
    fn TLS_client_method() -> *const SslMethod;
    fn TLS_server_method() -> *const SslMethod;

    fn SSL_CTX_new(method: *const SslMethod) -> *mut SslCtx;
    fn SSL_CTX_free(ctx: *mut SslCtx);
    fn SSL_CTX_ctrl(ctx: *mut SslCtx, cmd: c_int, larg: c_long, parg: *mut c_void) -> c_long;
    fn SSL_CTX_set_default_verify_paths(ctx: *mut SslCtx) -> c_int;
    fn SSL_CTX_set_verify(ctx: *mut SslCtx, mode: c_int, callback: *const c_void);
    fn SSL_CTX_load_verify_locations(
        ctx: *mut SslCtx,
        ca_file: *const c_char,
        ca_path: *const c_char,
    ) -> c_int;
    fn SSL_CTX_use_certificate_chain_file(ctx: *mut SslCtx, file: *const c_char) -> c_int;
    fn SSL_CTX_use_PrivateKey_file(ctx: *mut SslCtx, file: *const c_char, ty: c_int) -> c_int;
    fn SSL_CTX_check_private_key(ctx: *const SslCtx) -> c_int;

    fn SSL_new(ctx: *mut SslCtx) -> *mut Ssl;
    fn SSL_free(ssl: *mut Ssl);
    fn SSL_set_fd(ssl: *mut Ssl, fd: c_int) -> c_int;
    fn SSL_ctrl(ssl: *mut Ssl, cmd: c_int, larg: c_long, parg: *mut c_void) -> c_long;
    fn SSL_set_hostflags(ssl: *mut Ssl, flags: c_uint);
    fn SSL_set1_host(ssl: *mut Ssl, hostname: *const c_char) -> c_int;
    fn SSL_get0_param(ssl: *mut Ssl) -> *mut X509VerifyParam;
    fn X509_VERIFY_PARAM_set1_ip_asc(param: *mut X509VerifyParam, ipasc: *const c_char) -> c_int;
    fn SSL_get_verify_result(ssl: *const Ssl) -> c_long;

    fn SSL_connect(ssl: *mut Ssl) -> c_int;
    fn SSL_accept(ssl: *mut Ssl) -> c_int;
    fn SSL_read(ssl: *mut Ssl, buf: *mut c_void, num: c_int) -> c_int;
    fn SSL_write(ssl: *mut Ssl, buf: *const c_void, num: c_int) -> c_int;
    fn SSL_shutdown(ssl: *mut Ssl) -> c_int;
    fn SSL_get_error(ssl: *const Ssl, ret: c_int) -> c_int;

    fn ERR_get_error() -> c_ulong;
    fn ERR_error_string_n(e: c_ulong, buf: *mut c_char, len: usize);
}

fn clear_openssl_errors() {
    while unsafe { ERR_get_error() } != 0 {}
}

fn drain_openssl_errors() -> String {
    let mut parts = Vec::new();
    let mut buf = [0 as c_char; 256];
    loop {
        let code = unsafe { ERR_get_error() };
        if code == 0 {
            break;
        }
        unsafe { ERR_error_string_n(code, buf.as_mut_ptr(), buf.len()) };
        let s = unsafe { CStr::from_ptr(buf.as_ptr()) }
            .to_string_lossy()
            .into_owned();
        parts.push(s);
    }
    if parts.is_empty() {
        "unknown OpenSSL error".to_owned()
    } else {
        parts.join("; ")
    }
}

fn ssl_io_error_from_code(err_code: c_int, context: &str) -> io::Error {
    let detail = drain_openssl_errors();
    if err_code == SSL_ERROR_SYSCALL {
        let os_err = io::Error::last_os_error();
        if os_err.raw_os_error().unwrap_or(0) != 0 {
            return io::Error::new(os_err.kind(), format!("{context}: {os_err} ({detail})"));
        }
        return io::Error::new(
            io::ErrorKind::UnexpectedEof,
            format!("{context}: unexpected TLS EOF ({detail})"),
        );
    }
    if matches!(err_code, SSL_ERROR_WANT_READ | SSL_ERROR_WANT_WRITE) {
        let os_err = io::Error::last_os_error();
        if os_err.raw_os_error().unwrap_or(0) != 0 {
            return io::Error::new(os_err.kind(), format!("{context}: {os_err}"));
        }
        return io::Error::new(io::ErrorKind::WouldBlock, format!("{context}: would block"));
    }
    io::Error::other(format!("{context} (ssl_err={err_code}): {detail}"))
}

fn should_retry_ssl(err_code: c_int) -> bool {
    matches!(
        err_code,
        SSL_ERROR_WANT_READ | SSL_ERROR_WANT_WRITE | SSL_ERROR_SYSCALL
    ) && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsClientConfig {
    pub verify_peer: bool,
    pub verify_hostname: bool,
    pub ca_cert_path: Option<String>,
}

impl Default for TlsClientConfig {
    fn default() -> Self {
        Self {
            verify_peer: true,
            verify_hostname: true,
            ca_cert_path: None,
        }
    }
}

pub struct TlsStream {
    ssl: *mut Ssl,
    owned_ctx: *mut SslCtx,
    tcp: TcpStream,
}

unsafe impl Send for TlsStream {}

impl fmt::Debug for TlsStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsStream").finish_non_exhaustive()
    }
}

unsafe fn configure_ctx_defaults(ctx: *mut SslCtx) -> Result<(), String> {
    let _ = unsafe { SSL_CTX_ctrl(ctx, SSL_CTRL_MODE, SSL_MODE_AUTO_RETRY, ptr::null_mut()) };
    if unsafe { SSL_CTX_ctrl(ctx, SSL_CTRL_GET_MIN_PROTO_VERSION, 0, ptr::null_mut()) }
        >= TLS1_2_VERSION
    {
        return Ok(());
    }
    let rc = unsafe {
        SSL_CTX_ctrl(
            ctx,
            SSL_CTRL_SET_MIN_PROTO_VERSION,
            TLS1_2_VERSION,
            ptr::null_mut(),
        )
    };
    if rc == 1 {
        Ok(())
    } else {
        Err(format!(
            "SSL_CTX_set_min_proto_version(TLS1.2) failed: {}",
            drain_openssl_errors()
        ))
    }
}

impl TlsStream {
    pub fn set_read_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        self.tcp.set_read_timeout(dur)
    }

    pub fn set_write_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        self.tcp.set_write_timeout(dur)
    }

    pub fn connect(
        tcp: TcpStream,
        server_name: &str,
        config: &TlsClientConfig,
    ) -> io::Result<Self> {
        if !config.verify_peer && config.verify_hostname {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "verify_hostname requires verify_peer",
            ));
        }
        if config.verify_peer && config.verify_hostname && server_name.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "server_name is required for hostname verification",
            ));
        }
        clear_openssl_errors();
        let ctx = unsafe { SSL_CTX_new(TLS_client_method()) };
        if ctx.is_null() {
            return Err(io::Error::other(format!(
                "SSL_CTX_new failed: {}",
                drain_openssl_errors()
            )));
        }

        let setup_res: io::Result<*mut Ssl> = (|| {
            unsafe { configure_ctx_defaults(ctx) }.map_err(io::Error::other)?;
            if config.verify_peer {
                if let Some(ca_path) = &config.ca_cert_path {
                    let c_ca = CString::new(ca_path.as_str()).map_err(|_| {
                        io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "ca_cert_path contains interior NUL byte",
                        )
                    })?;
                    let ok =
                        unsafe { SSL_CTX_load_verify_locations(ctx, c_ca.as_ptr(), ptr::null()) };
                    if ok != 1 {
                        return Err(io::Error::other(format!(
                            "SSL_CTX_load_verify_locations failed: {}",
                            drain_openssl_errors()
                        )));
                    }
                } else if unsafe { SSL_CTX_set_default_verify_paths(ctx) } != 1 {
                    return Err(io::Error::other(format!(
                        "SSL_CTX_set_default_verify_paths failed: {}",
                        drain_openssl_errors()
                    )));
                }
                unsafe { SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, ptr::null()) };
            } else {
                unsafe { SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, ptr::null()) };
            }

            let ssl = unsafe { SSL_new(ctx) };
            if ssl.is_null() {
                return Err(io::Error::other(format!(
                    "SSL_new failed: {}",
                    drain_openssl_errors()
                )));
            }

            if !server_name.is_empty() {
                let c_host = CString::new(server_name).map_err(|_| {
                    unsafe { SSL_free(ssl) };
                    io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "server_name contains interior NUL byte",
                    )
                })?;

                let is_ip = server_name.parse::<IpAddr>().is_ok();
                if !is_ip {
                    let sni_ok = unsafe {
                        SSL_ctrl(
                            ssl,
                            SSL_CTRL_SET_TLSEXT_HOSTNAME,
                            TLSEXT_NAMETYPE_HOST_NAME,
                            c_host.as_ptr().cast_mut().cast::<c_void>(),
                        )
                    };
                    if sni_ok != 1 {
                        unsafe { SSL_free(ssl) };
                        return Err(io::Error::other(format!(
                            "failed to set TLS SNI hostname: {}",
                            drain_openssl_errors()
                        )));
                    }
                }

                if config.verify_peer && config.verify_hostname {
                    if is_ip {
                        let param = unsafe { SSL_get0_param(ssl) };
                        let ip_ok = if param.is_null() {
                            0
                        } else {
                            unsafe { X509_VERIFY_PARAM_set1_ip_asc(param, c_host.as_ptr()) }
                        };
                        if ip_ok != 1 {
                            unsafe { SSL_free(ssl) };
                            return Err(io::Error::other(format!(
                                "X509_VERIFY_PARAM_set1_ip_asc failed: {}",
                                drain_openssl_errors()
                            )));
                        }
                    } else {
                        unsafe { SSL_set_hostflags(ssl, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS) };
                        let host_ok = unsafe { SSL_set1_host(ssl, c_host.as_ptr()) };
                        if host_ok != 1 {
                            unsafe { SSL_free(ssl) };
                            return Err(io::Error::other(format!(
                                "SSL_set1_host failed: {}",
                                drain_openssl_errors()
                            )));
                        }
                    }
                }
            }

            let fd = tcp.as_raw_fd();
            let fd_ok = unsafe { SSL_set_fd(ssl, fd) };
            if fd_ok != 1 {
                unsafe { SSL_free(ssl) };
                return Err(io::Error::other(format!(
                    "SSL_set_fd failed: {}",
                    drain_openssl_errors()
                )));
            }

            loop {
                clear_openssl_errors();
                let conn_rc = unsafe { SSL_connect(ssl) };
                if conn_rc == 1 {
                    break;
                }
                let err_code = unsafe { SSL_get_error(ssl, conn_rc) };
                if should_retry_ssl(err_code) {
                    continue;
                }
                let err = ssl_io_error_from_code(err_code, "TLS client handshake failed");
                unsafe { SSL_free(ssl) };
                return Err(err);
            }

            if config.verify_peer {
                let verify_rc = unsafe { SSL_get_verify_result(ssl) };
                if verify_rc != X509_V_OK {
                    unsafe { SSL_free(ssl) };
                    return Err(io::Error::other(format!(
                        "TLS peer certificate verification failed (code={verify_rc})"
                    )));
                }
            }

            Ok(ssl)
        })();

        match setup_res {
            Ok(ssl) => Ok(Self {
                ssl,
                owned_ctx: ctx,
                tcp,
            }),
            Err(e) => {
                unsafe { SSL_CTX_free(ctx) };
                Err(e)
            }
        }
    }
}

impl Read for TlsStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        let max_len = buf.len().min(c_int::MAX as usize) as c_int;
        loop {
            clear_openssl_errors();
            let rc = unsafe { SSL_read(self.ssl, buf.as_mut_ptr().cast::<c_void>(), max_len) };
            if rc > 0 {
                return Ok(rc as usize);
            }
            let err_code = unsafe { SSL_get_error(self.ssl, rc) };
            if err_code == SSL_ERROR_ZERO_RETURN {
                return Ok(0);
            }
            if should_retry_ssl(err_code) {
                continue;
            }
            return Err(ssl_io_error_from_code(err_code, "TLS read failed"));
        }
    }
}

impl Write for TlsStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        let max_len = buf.len().min(c_int::MAX as usize) as c_int;
        loop {
            clear_openssl_errors();
            let rc = unsafe { SSL_write(self.ssl, buf.as_ptr().cast::<c_void>(), max_len) };
            if rc > 0 {
                return Ok(rc as usize);
            }
            let err_code = unsafe { SSL_get_error(self.ssl, rc) };
            if should_retry_ssl(err_code) {
                continue;
            }
            return Err(ssl_io_error_from_code(err_code, "TLS write failed"));
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Drop for TlsStream {
    fn drop(&mut self) {
        if !self.ssl.is_null() {
            let _ = unsafe { SSL_shutdown(self.ssl) };
            unsafe { SSL_free(self.ssl) };
            self.ssl = ptr::null_mut();
        }
        if !self.owned_ctx.is_null() {
            unsafe { SSL_CTX_free(self.owned_ctx) };
            self.owned_ctx = ptr::null_mut();
        }
    }
}

pub struct TlsServerAcceptor {
    ctx: *mut SslCtx,
}

unsafe impl Send for TlsServerAcceptor {}

impl fmt::Debug for TlsServerAcceptor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsServerAcceptor").finish_non_exhaustive()
    }
}

impl TlsServerAcceptor {
    pub fn from_pem_files(cert_path: &str, key_path: &str) -> Result<Self, String> {
        clear_openssl_errors();
        let c_cert = CString::new(cert_path)
            .map_err(|_| "cert_path contains interior NUL byte".to_owned())?;
        let c_key =
            CString::new(key_path).map_err(|_| "key_path contains interior NUL byte".to_owned())?;

        let method = unsafe { TLS_server_method() };
        let ctx = unsafe { SSL_CTX_new(method) };
        if ctx.is_null() {
            return Err(format!("SSL_CTX_new failed: {}", drain_openssl_errors()));
        }
        if let Err(err) = unsafe { configure_ctx_defaults(ctx) } {
            unsafe { SSL_CTX_free(ctx) };
            return Err(err);
        }

        let cert_ok = unsafe { SSL_CTX_use_certificate_chain_file(ctx, c_cert.as_ptr()) };
        if cert_ok != 1 {
            let err = drain_openssl_errors();
            unsafe { SSL_CTX_free(ctx) };
            return Err(format!("SSL_CTX_use_certificate_chain_file failed: {err}"));
        }

        let key_ok = unsafe { SSL_CTX_use_PrivateKey_file(ctx, c_key.as_ptr(), SSL_FILETYPE_PEM) };
        if key_ok != 1 {
            let err = drain_openssl_errors();
            unsafe { SSL_CTX_free(ctx) };
            return Err(format!("SSL_CTX_use_PrivateKey_file failed: {err}"));
        }

        let match_ok = unsafe { SSL_CTX_check_private_key(ctx) };
        if match_ok != 1 {
            let err = drain_openssl_errors();
            unsafe { SSL_CTX_free(ctx) };
            return Err(format!("SSL_CTX_check_private_key failed: {err}"));
        }

        Ok(Self { ctx })
    }

    pub fn accept(&self, tcp: TcpStream) -> Result<TlsStream, String> {
        clear_openssl_errors();
        let ssl = unsafe { SSL_new(self.ctx) };
        if ssl.is_null() {
            return Err(format!("SSL_new failed: {}", drain_openssl_errors()));
        }

        let fd = tcp.as_raw_fd();
        let fd_ok = unsafe { SSL_set_fd(ssl, fd) };
        if fd_ok != 1 {
            let err = drain_openssl_errors();
            unsafe { SSL_free(ssl) };
            return Err(format!("SSL_set_fd failed: {err}"));
        }

        loop {
            clear_openssl_errors();
            let rc = unsafe { SSL_accept(ssl) };
            if rc == 1 {
                break;
            }
            let err_code = unsafe { SSL_get_error(ssl, rc) };
            if should_retry_ssl(err_code) {
                continue;
            }
            let err = ssl_io_error_from_code(err_code, "TLS server accept failed");
            unsafe { SSL_free(ssl) };
            return Err(err.to_string());
        }

        Ok(TlsStream {
            ssl,
            owned_ctx: ptr::null_mut(),
            tcp,
        })
    }
}

impl Drop for TlsServerAcceptor {
    fn drop(&mut self) {
        if !self.ctx.is_null() {
            unsafe { SSL_CTX_free(self.ctx) };
            self.ctx = ptr::null_mut();
        }
    }
}
