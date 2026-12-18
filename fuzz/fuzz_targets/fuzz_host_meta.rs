#![no_main]

use dana_core::frontend::json::parse as parse_json;
use dana_core::host::lock::parse_lock;
use dana_core::host::lock_fmt::format_lock;
use dana_core::host::policy::parse_policy;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 64 * 1024 {
        return;
    }
    let _ = parse_policy(data);
    if let Ok(lock) = parse_lock(data) {
        let formatted = format_lock(&lock);
        assert!(parse_lock(formatted.as_bytes()).is_ok());
    }
    if let Ok(text) = std::str::from_utf8(data) {
        let _ = parse_json(text);
    }
});
