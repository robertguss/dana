#![forbid(unsafe_code)]

mod http1;
pub mod link;
pub mod paginate;
pub mod ssrf;
mod wire;

pub use paginate::{HttpsFetchContext, HttpsFetchStats, stream_https_source};

use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::time::Duration;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpsLimits {
    pub max_header_bytes: usize,
    pub max_page_bytes: usize,
    pub max_total_bytes: usize,
    pub wall_timeout: Duration,
    pub connect_timeout: Duration,
    pub io_timeout: Duration,
}

impl Default for HttpsLimits {
    fn default() -> Self {
        Self {
            max_header_bytes: 64 * 1024,
            max_page_bytes: 32 * 1024 * 1024,
            max_total_bytes: 256 * 1024 * 1024,
            wall_timeout: Duration::from_secs(60),
            connect_timeout: Duration::from_secs(10),
            io_timeout: Duration::from_secs(30),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpsEndpointOverride {
    pub connect_addr: SocketAddr,
    pub ca_cert_path: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HttpsRuntimeOptions {
    pub overrides: BTreeMap<String, HttpsEndpointOverride>,
    pub limits: HttpsLimits,
}

#[derive(Clone, Debug)]
pub(super) struct HttpsTargetPin {
    pub(super) addrs: Vec<SocketAddr>,
    pub(super) ca_cert_path: Option<String>,
}
