#![forbid(unsafe_code)]

use crate::host::{is_valid_https_host, is_valid_https_path};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, ToSocketAddrs};

pub fn validate_target_host_path(host: &str, path: &str) -> Result<(), String> {
    if host.parse::<IpAddr>().is_ok() || !is_valid_https_host(host) {
        return Err("invalid or forbidden HTTPS host".into());
    }
    if !is_valid_https_path(path) {
        return Err("invalid or forbidden HTTPS path".into());
    }
    Ok(())
}

pub fn validate_bearer_token(token: &[u8]) -> Result<&str, String> {
    if token.is_empty() {
        return Err("HTTPS bearer credential cannot be empty".into());
    }
    if token.len() > 8192 {
        return Err("HTTPS bearer credential exceeds maximum length".into());
    }
    if !token.iter().all(|&b| (0x21..=0x7E).contains(&b)) {
        return Err("HTTPS bearer credential contains forbidden characters".into());
    }
    std::str::from_utf8(token).map_err(|_| "HTTPS bearer credential is not valid ASCII".to_owned())
}

#[must_use]
pub fn is_globally_routable_ip(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => is_globally_routable_v4(v4),
        IpAddr::V6(v6) => is_globally_routable_v6(v6),
    }
}

#[must_use]
fn is_globally_routable_v4(ip: Ipv4Addr) -> bool {
    let [a, b, c, _d] = ip.octets();
    if a == 0 {
        return false;
    }
    if a == 10 {
        return false;
    }
    if a == 100 && (b & 0xC0) == 64 {
        return false;
    }
    if a == 127 {
        return false;
    }
    if a == 169 && b == 254 {
        return false;
    }
    if a == 172 && (b & 0xF0) == 16 {
        return false;
    }
    if a == 192 && b == 0 && c == 0 {
        return false;
    }
    if a == 192 && b == 0 && c == 2 {
        return false;
    }
    if a == 192 && b == 168 {
        return false;
    }
    if a == 198 && (b & 0xFE) == 18 {
        return false;
    }
    if a == 198 && b == 51 && c == 100 {
        return false;
    }
    if a == 203 && b == 0 && c == 113 {
        return false;
    }
    if a >= 224 {
        return false;
    }
    true
}

#[must_use]
fn is_globally_routable_v6(ip: Ipv6Addr) -> bool {
    if ip.is_unspecified() || ip.is_loopback() || ip.is_multicast() {
        return false;
    }
    if ip.to_ipv4_mapped().is_some() {
        return false;
    }
    let s = ip.segments();
    if s[0] == 0 && s[1] == 0 && s[2] == 0 && s[3] == 0 && s[4] == 0 && s[5] == 0 {
        return false;
    }
    if (s[0] & 0xFE00) == 0xFC00 {
        return false;
    }
    if (s[0] & 0xFFC0) == 0xFE80 || (s[0] & 0xFFC0) == 0xFEC0 {
        return false;
    }
    if (s[0] & 0xE000) != 0x2000 {
        return false;
    }
    if s[0] == 0x2001 && s[1] == 0x0DB8 {
        return false;
    }
    if s[0] == 0x2001 && s[1] == 0x0002 && s[2] == 0x0000 {
        return false;
    }
    if s[0] == 0x2001 && s[1] == 0x0000 {
        return false;
    }
    if s[0] == 0x2001 && ((s[1] & 0xFFF0) == 0x0010 || (s[1] & 0xFFF0) == 0x0020) {
        return false;
    }
    if s[0] == 0x2002 {
        return false;
    }
    true
}

pub fn resolve_and_pin(host: &str, port: u16) -> Result<Vec<SocketAddr>, String> {
    if port != 443 {
        return Err("HTTPS port must be 443".into());
    }
    if host.parse::<IpAddr>().is_ok() || !is_valid_https_host(host) {
        return Err("invalid or forbidden HTTPS host".into());
    }
    let resolved: Vec<SocketAddr> = (host, port)
        .to_socket_addrs()
        .map_err(|_| "HTTPS DNS resolution failed".to_owned())?
        .collect();
    if resolved.is_empty() {
        return Err("HTTPS DNS resolution returned no addresses".into());
    }
    let mut pinned = Vec::with_capacity(resolved.len());
    for addr in resolved {
        if !is_globally_routable_ip(addr.ip()) {
            return Err("HTTPS target resolved to forbidden non-global IP address".into());
        }
        if !pinned.contains(&addr) {
            pinned.push(addr);
        }
    }
    Ok(pinned)
}
